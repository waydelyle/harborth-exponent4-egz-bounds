#!/usr/bin/env python3
"""
Generate publication-grade PNG figures for the repository:
  1. figures/fig1_harborth_families.png
  2. figures/fig2_exponent4_landscape.png

Renders square SVG canvases via macOS QuickLook (`qlmanage`) to avoid viewport
cropping, crops cleanly to the target landscape height, validates XML strictly,
and optimizes PNG compression (pure Python stdlib) so every figure is crisp
and <= 150 KB.
"""

import math
import os
import struct
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape
import zlib

FIG_DIR = os.path.dirname(os.path.abspath(__file__))


def _png_chunk(chunk_type: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(chunk_type + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + chunk_type + data + struct.pack(">I", crc)


def _paeth(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def crop_and_optimize_png(in_path: str, out_path: str, crop_height: int) -> int:
    """
    Decode an 8-bit RGB/RGBA PNG rendered from a square SVG canvas, crop to
    `crop_height` rows, composite opaque RGB over white, and re-encode with
    zlib level 9 (trying Sub and Paeth filters, keeping the smaller output).
    """
    raw = open(in_path, "rb").read()
    assert raw[:8] == b"\x89PNG\r\n\x1a\n"
    pos = 8
    width = height = bit_depth = color_type = 0
    idat = bytearray()
    while pos < len(raw):
        length = struct.unpack(">I", raw[pos : pos + 4])[0]
        ctype = raw[pos + 4 : pos + 8]
        cdata = raw[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, _, _, interlace = struct.unpack(">IIBBBBB", cdata)
            assert bit_depth == 8 and interlace == 0 and color_type in (2, 6)
        elif ctype == b"IDAT":
            idat.extend(cdata)
        elif ctype == b"IEND":
            break

    bpp = 4 if color_type == 6 else 3
    stride = width * bpp
    decompressed = zlib.decompress(bytes(idat))
    prev = bytearray(stride)
    rgb_rows = []
    idx = 0
    keep_h = min(height, crop_height)
    for y in range(keep_h):
        ftype = decompressed[idx]
        idx += 1
        row = bytearray(decompressed[idx : idx + stride])
        idx += stride
        if ftype == 1:
            for i in range(bpp, stride):
                row[i] = (row[i] + row[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(stride):
                row[i] = (row[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(stride):
                left = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((left + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(stride):
                left = row[i - bpp] if i >= bpp else 0
                up = prev[i]
                up_left = prev[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + _paeth(left, up, up_left)) & 0xFF
        prev = row
        if bpp == 4:
            rgb = bytearray(width * 3)
            for x in range(width):
                r, g, b, a = row[4 * x], row[4 * x + 1], row[4 * x + 2], row[4 * x + 3]
                if a == 255:
                    rgb[3 * x] = r
                    rgb[3 * x + 1] = g
                    rgb[3 * x + 2] = b
                else:
                    rgb[3 * x] = (r * a + 255 * (255 - a)) // 255
                    rgb[3 * x + 1] = (g * a + 255 * (255 - a)) // 255
                    rgb[3 * x + 2] = (b * a + 255 * (255 - a)) // 255
            rgb_rows.append(bytes(rgb))
        else:
            rgb_rows.append(bytes(row))

    # Encode using adaptive row filter (choose min absolute sum among None/Sub/Up)
    row_len = width * 3
    prev_rgb = bytes(row_len)
    enc = bytearray()
    for rbytes in rgb_rows:
        # Sub filter (type 1)
        f1 = bytearray(row_len)
        f1[0:3] = rbytes[0:3]
        for i in range(3, row_len):
            f1[i] = (rbytes[i] - rbytes[i - 3]) & 0xFF
        # Up filter (type 2)
        f2 = bytes((rbytes[i] - prev_rgb[i]) & 0xFF for i in range(row_len))
        s1 = sum(x if x < 128 else 256 - x for x in f1)
        s2 = sum(x if x < 128 else 256 - x for x in f2)
        if s1 <= s2:
            enc.append(1)
            enc.extend(f1)
        else:
            enc.append(2)
            enc.extend(f2)
        prev_rgb = rbytes

    comp = zlib.compress(bytes(enc), level=9)
    ihdr = struct.pack(">IIBBBBB", width, keep_h, 8, 2, 0, 0, 0)
    png_out = b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", ihdr) + _png_chunk(b"IDAT", comp) + _png_chunk(b"IEND", b"")
    with open(out_path, "wb") as f:
        f.write(png_out)
    return len(png_out)


def render_svg_to_png(svg_text: str, out_png: str, canvas_size: int, crop_height: int) -> int:
    assert "\u2014" not in svg_text and "\u2013" not in svg_text, "Forbidden em/en dash in SVG"
    # Validate strict XML well-formedness before rendering
    ET.fromstring(svg_text)
    with tempfile.TemporaryDirectory() as td:
        svg_path = os.path.join(td, "chart.svg")
        with open(svg_path, "w") as f:
            f.write(svg_text)
        subprocess.run(
            ["qlmanage", "-t", "-s", str(canvas_size), "-o", td, svg_path],
            check=True,
            capture_output=True,
        )
        rendered = os.path.join(td, "chart.svg.png")
        assert os.path.exists(rendered), "qlmanage did not produce PNG"
        return crop_and_optimize_png(rendered, out_png, crop_height)


def build_fig1_svg() -> str:
    W = 1200
    H = 760
    # Square viewport W x W so qlmanage renders 1:1 without horizontal cropping; cropped to H afterwards.
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">']
    svg.append("""
  <defs>
    <style>
      .bg { fill: #ffffff; }
      .panel { fill: #fafbfc; stroke: #cbd5e1; stroke-width: 1.4; }
      .title { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 21px; font-weight: 700; fill: #0f172a; }
      .subtitle { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13px; font-weight: 400; fill: #475569; }
      .axis { stroke: #334155; stroke-width: 1.5; }
      .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 4,4; }
      .tick { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12px; fill: #334155; }
      .subtick { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 10.5px; fill: #64748b; }
      .label { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13.5px; font-weight: 600; fill: #1e293b; }
      .legend { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12px; fill: #1e293b; }
      .annot { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: 700; }
      .tblh { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11px; font-weight: 700; fill: #334155; }
      .tbl { font-family: Menlo, Monaco, monospace; font-size: 11px; fill: #1e293b; }
      .halo { stroke: #fafbfc; stroke-width: 3.5; paint-order: stroke; }
      .foot { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11px; fill: #64748b; }
    </style>
  </defs>
""")
    svg.append(f'  <rect class="bg" x="0" y="0" width="{W}" height="{W}"/>')
    svg.append(f'  <text class="title" x="34" y="36">{escape("Exact Harborth Constants for C_4^b and C_2 + C_4^b (All Ranks b >= 1)")}</text>')
    svg.append(f'  <text class="subtitle" x="34" y="57">{escape("Coset weak-Sidon bounds (Theorems 1-2) resolve both infinite families against prior sequence upper bounds (shown: b = 1..6)")}</text>')

    ax0, ay0, aw, ah = 100, 98, 975, 530
    svg.append(f'  <rect class="panel" x="34" y="76" width="1132" height="638" rx="9"/>')

    y_min_log, y_max_log = 0.52, 3.64

    def px(b):
        return ax0 + (b - 0.8) / (6.2 - 0.8) * aw

    def py(val):
        lv = math.log10(val)
        return ay0 + ah - (lv - y_min_log) / (y_max_log - y_min_log) * ah

    for v in [5, 10, 20, 50, 100, 200, 500, 1000, 3000]:
        yy = py(v)
        svg.append(f'  <line class="grid" x1="{ax0}" y1="{yy:.1f}" x2="{ax0 + aw}" y2="{yy:.1f}"/>')
        svg.append(f'  <text class="tick" x="{ax0 - 10}" y="{yy + 4:.1f}" text-anchor="end">{v}</text>')

    for b in range(1, 7):
        xx = px(b)
        svg.append(f'  <line class="grid" x1="{xx:.1f}" y1="{ay0}" x2="{xx:.1f}" y2="{ay0 + ah}"/>')
        svg.append(f'  <text class="tick" x="{xx:.1f}" y="{ay0 + ah + 20}" text-anchor="middle">b = {b}</text>')
        svg.append(f'  <text class="subtick" x="{xx:.1f}" y="{ay0 + ah + 35}" text-anchor="middle">|C_4^b| = {4**b}</text>')

    svg.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0 + ah}"/>')
    svg.append(f'  <line class="axis" x1="{ax0}" y1="{ay0 + ah}" x2="{ax0 + aw}" y2="{ay0 + ah}"/>')
    svg.append(f'  <text class="label" x="{ax0 + aw/2:.1f}" y="{ay0 + ah + 60}" text-anchor="middle">Rank b of Homocyclic Factor C_4^b</text>')
    svg.append(f'  <text class="label" transform="translate({ax0 - 52},{ay0 + ah/2:.1f}) rotate(-90)" text-anchor="middle">Harborth Constant / Upper Bound (log scale)</text>')

    # Shaded resolved interval [2^(b+1)+1, 3*2^b+1] for C_4^b, b >= 3
    poly = [f"{px(b):.1f},{py(3 * (2**b) + 1):.1f}" for b in range(3, 7)] + [
        f"{px(b):.1f},{py(2**(b+1) + 1):.1f}" for b in range(6, 2, -1)
    ]
    svg.append(f'  <polygon points="{" ".join(poly)}" fill="#dbeafe" opacity="0.72"/>')

    curves = [
        ("Kemnitz (1983) general UB for C_4^b: 3 * 4^(b-1) + 1", [(b, 3 * (4**(b - 1)) + 1) for b in range(2, 7)], "#dc2626", "7,4", "square"),
        ("Edel et al. (2007) prior UB s(C_2 + C_4^b) = 2^(b+2) + 1", [(b, 2**(b + 2) + 1) for b in range(1, 7)], "#b45309", "6,3", "invtri"),
        ("Harborth (1973) prior UB s(C_4^b) = 3 * 2^b + 1", [(b, 3 * (2**b) + 1) for b in range(1, 7)], "#f59e0b", "3,3", "diamond"),
        ("Exact Theorem 2: g(C_2 + C_4^b) = 5 * 2^(b-1) + 1", [(b, 5 * (2**(b - 1)) + 1) for b in range(1, 7)], "#7c3aed", "", "triangle"),
        ("Exact Theorem 1: g(C_4^b) = 2^(b+1) + 1", [(b, 2**(b + 1) + 1) for b in range(1, 7)], "#0284c7", "", "circle"),
    ]

    for _, pts, col, dash, marker in curves:
        d_str = " ".join(f"{'M' if i == 0 else 'L'}{px(b):.1f},{py(v):.1f}" for i, (b, v) in enumerate(pts))
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ""
        svg.append(f'  <path d="{d_str}" fill="none" stroke="{col}" stroke-width="2.5"{dash_attr}/>')
        for b, v in pts:
            x, y = px(b), py(v)
            if marker == "circle":
                svg.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{col}" stroke="#ffffff" stroke-width="1.3"/>')
            elif marker == "square":
                svg.append(f'  <rect x="{x-4.4:.1f}" y="{y-4.4:.1f}" width="8.8" height="8.8" fill="{col}" stroke="#ffffff" stroke-width="1.2"/>')
            elif marker == "diamond":
                svg.append(f'  <polygon points="{x:.1f},{y-5.5:.1f} {x+5.5:.1f},{y:.1f} {x:.1f},{y+5.5:.1f} {x-5.5:.1f},{y:.1f}" fill="{col}" stroke="#ffffff" stroke-width="1.2"/>')
            elif marker == "invtri":
                svg.append(f'  <polygon points="{x:.1f},{y+5.5:.1f} {x+5:.1f},{y-4.5:.1f} {x-5:.1f},{y-4.5:.1f}" fill="{col}" stroke="#ffffff" stroke-width="1.2"/>')
            else:
                svg.append(f'  <polygon points="{x:.1f},{y-5.5:.1f} {x+5:.1f},{y+4.5:.1f} {x-5:.1f},{y+4.5:.1f}" fill="{col}" stroke="#ffffff" stroke-width="1.2"/>')

    # Non-overlapping endpoint labels at b = 6 (right margin) + Kemnitz points + Theorem 1 below
    right_x = px(6) + 12
    end_labels = [
        (3073, "3073", "#b91c1c", 4),
        (257, "257", "#92400e", -2),
        (193, "193", "#d97706", 2),
        (161, "161", "#6d28d9", 4),
        (129, "129", "#0369a1", 9),
    ]
    for v, txt, col, dy in end_labels:
        svg.append(f'  <text class="annot halo" x="{right_x:.1f}" y="{py(v) + dy:.1f}" fill="{col}" text-anchor="start">{txt}</text>')

    for b, v in [(3, 49), (4, 193), (5, 769)]:
        svg.append(f'  <text class="annot halo" x="{px(b):.1f}" y="{py(v) - 11:.1f}" fill="#b91c1c" text-anchor="middle">{v}</text>')
    for b, v in [(1, 5), (2, 9), (3, 17), (4, 33), (5, 65)]:
        svg.append(f'  <text class="annot halo" x="{px(b):.1f}" y="{py(v) + 19:.1f}" fill="#0369a1" text-anchor="middle">{v}</text>')

    # Legend box (top-left)
    lx, ly = ax0 + 16, ay0 + 12
    svg.append(f'  <rect x="{lx}" y="{ly}" width="435" height="136" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" rx="7"/>')
    for idx, (name, _, col, dash, _) in enumerate(curves):
        yy = ly + 23 + idx * 23.5
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ""
        svg.append(f'  <line x1="{lx+14}" y1="{yy-4}" x2="{lx+46}" y2="{yy-4}" stroke="{col}" stroke-width="2.6"{dash_attr}/>')
        svg.append(f'  <text class="legend" x="{lx+55}" y="{yy}">{escape(name)}</text>')

    # Clean exact value table in the open lower-right area (clear of b=4 and b=5 labels)
    tx, ty = 716, 470
    svg.append(f'  <rect x="{tx}" y="{ty}" width="404" height="146" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" rx="7"/>')
    svg.append(f'  <text class="tblh" x="{tx+12}" y="{ty+20}">Exact Values vs Prior Sequence UBs (b = 1..6)</text>')
    svg.append(f'  <line x1="{tx+10}" y1="{ty+27}" x2="{tx+394}" y2="{ty+27}" stroke="#e2e8f0"/>')
    rows = [
        ("b",            ["1", "2", "3", "4", "5", "6"], "#334155"),
        ("g(C_4^b)",     ["5", "9", "17", "33", "65", "129"], "#0369a1"),
        ("s(C_4^b)",     ["7", "13", "25", "49", "97", "193"], "#b45309"),
        ("g(C_2+C_4^b)", ["6", "11", "21", "41", "81", "161"], "#6d28d9"),
        ("s(C_2+C_4^b)", ["9", "17", "33", "65", "129", "257"], "#92400e"),
    ]
    cols_x = [tx + 12, tx + 130, tx + 174, tx + 218, tx + 264, tx + 314, tx + 372]
    for r_idx, (rlabel, vals, rcol) in enumerate(rows):
        ry = ty + 46 + r_idx * 22
        svg.append(f'  <text class="tbl" x="{cols_x[0]}" y="{ry}" fill="{rcol}" font-weight="700">{escape(rlabel)}</text>')
        for c_idx, val in enumerate(vals):
            svg.append(f'  <text class="tbl" x="{cols_x[c_idx + 1]}" y="{ry}" fill="{rcol}" text-anchor="end">{val}</text>')

    svg.append(f'  <text class="foot" x="34" y="{H - 18}">{escape("Shaded blue band: prior interval [2^(b+1)+1, 3*2^b+1] for g(C_4^b) resolved by Theorem 1 for all b >= 3. Product witnesses checked through b = 5 (2,351,257 quartets).")}</text>')
    svg.append("</svg>")
    return "\n".join(svg)


def build_fig2_svg() -> str:
    W = 1200
    H = 790
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">']
    svg.append("""
  <defs>
    <style>
      .bg { fill: #ffffff; }
      .panel { fill: #fafbfc; stroke: #cbd5e1; stroke-width: 1.4; }
      .title { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 21px; font-weight: 700; fill: #0f172a; }
      .subtitle { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13px; font-weight: 400; fill: #475569; }
      .axis { stroke: #334155; stroke-width: 1.5; }
      .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 4,4; }
      .tick { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11.5px; fill: #334155; }
      .label { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13.5px; font-weight: 600; fill: #1e293b; }
      .legend { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12px; fill: #1e293b; }
      .annot { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: 700; }
      .mono { font-family: Menlo, Monaco, monospace; font-size: 11.5px; fill: #1e293b; }
      .foot { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 11px; fill: #475569; }
    </style>
  </defs>
""")
    svg.append(f'  <rect class="bg" x="0" y="0" width="{W}" height="{W}"/>')
    svg.append(f'  <text class="title" x="34" y="36">{escape("Certified Exponent-4 Harborth Landscape g(C_2^a + C_4^b) vs Prior Literature Bounds")}</text>')
    svg.append(f'  <text class="subtitle" x="34" y="57">{escape("Theorems 1-3 + 6 LRAT-certified constants (10 pure-RUP proofs, 576,473 RUP additions, 0 RAT steps)")}</text>')

    svg.append('  <rect class="panel" x="34" y="76" width="1132" height="656" rx="9"/>')

    # Legend bar
    svg.append('  <rect x="52" y="90" width="940" height="30" fill="#ffffff" stroke="#cbd5e1" rx="6"/>')
    b_leg = [
        ("Certified Exact g(G)", "#0284c7", 14),
        ("Theorem 3 Coset Weak-Sidon UB", "#10b981", 205),
        ("Prior Literature Upper Bound (EGZ s(G) / Embedding)", "#f59e0b", 475),
    ]
    for txt, col, dx in b_leg:
        svg.append(f'  <rect x="{52 + dx}" y="98" width="14" height="14" fill="{col}" rx="3"/>')
        svg.append(f'  <text class="legend" x="{72 + dx}" y="110">{escape(txt)}</text>')

    bx0, by0, bw, bh = 230, 134, 910, 526
    groups = [
        ("C_2^2 + C_4   (|G|=16)",    7,  7, 11, "Thm 3 + LRAT",                 "11 (Fan & Zhong 2016)"),
        ("C_2^3 + C_4   (|G|=32)",    9, 10, 13, "Hand proof + LRAT (-1 vs T3)", "13 (Zerdoum 2021)"),
        ("C_2 + C_4^2   (|G|=32)",   11, 11, 17, "Thm 2 + LRAT",                 "17 (Edel et al. 2007)"),
        ("C_2^4 + C_4   (|G|=64)",   13, 13, 37, "Thm 3 + LRAT",                 "37 (pigeonhole s<=37)"),
        ("C_2^2 + C_4^2 (|G|=64)",   13, 14, 33, "3-branch LRAT (-1 vs T3)",     "33 (emb. C_2+C_4^3)"),
        ("C_4^3         (|G|=64)",   17, 17, 25, "Thm 1 + LRAT",                 "25 (Harborth 1973)"),
        ("C_2 + C_4^3   (|G|=128)",  21, 21, 33, "Thm 2 + DP witness",           "33 (Edel et al. 2007)"),
        ("C_4^4         (|G|=256)",  33, 33, 49, "Thm 1 + DP witness",           "49 (Harborth 1973)"),
        ("C_2 + C_4^4   (|G|=512)",  41, 41, 65, "Thm 2 + DP witness",           "65 (Edel et al. 2007)"),
        ("C_4^5         (|G|=1024)", 65, 65, 97, "Thm 1 + DP witness",           "97 (Harborth 1973)"),
    ]
    max_x = 126.0

    def px(val):
        return bx0 + (val / max_x) * bw

    for v in range(0, 111, 10):
        xx = px(v)
        svg.append(f'  <line class="grid" x1="{xx:.1f}" y1="{by0}" x2="{xx:.1f}" y2="{by0 + bh}"/>')
        svg.append(f'  <text class="tick" x="{xx:.1f}" y="{by0 + bh + 18}" text-anchor="middle">{v}</text>')

    svg.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0 + bh}"/>')
    svg.append(f'  <line class="axis" x1="{bx0}" y1="{by0 + bh}" x2="{bx0 + bw}" y2="{by0 + bh}"/>')
    svg.append(f'  <text class="label" x="{bx0 + bw/2:.1f}" y="{by0 + bh + 44}" text-anchor="middle">Harborth Constant / Upper Bound Value</text>')

    row_h = (bh - 8) / len(groups)
    for idx, (gname, exact_v, thm3_v, prior_v, exact_tag, prior_tag) in enumerate(groups):
        yc = by0 + 4 + idx * row_h + row_h * 0.5
        bh_bar = 10.5
        svg.append(f'  <text class="mono" x="{bx0 - 10}" y="{yc + 4:.1f}" text-anchor="end">{escape(gname)}</text>')

        w_prior = (prior_v / max_x) * bw
        svg.append(f'  <rect x="{bx0}" y="{yc - 16:.1f}" width="{w_prior:.1f}" height="{bh_bar}" fill="#fbbf24" rx="2"/>')
        svg.append(f'  <text class="tick" x="{bx0 + w_prior + 6:.1f}" y="{yc - 7:.1f}">{escape(prior_tag)}</text>')

        w_t3 = (thm3_v / max_x) * bw
        svg.append(f'  <rect x="{bx0}" y="{yc - 4.2:.1f}" width="{w_t3:.1f}" height="{bh_bar}" fill="#10b981" rx="2"/>')
        if thm3_v != exact_v:
            svg.append(f'  <text class="tick" x="{bx0 + w_t3 + 6:.1f}" y="{yc + 4.8:.1f}" fill="#047857">{escape(f"Thm 3 UB = {thm3_v}")}</text>')

        w_ex = (exact_v / max_x) * bw
        svg.append(f'  <rect x="{bx0}" y="{yc + 7.6:.1f}" width="{w_ex:.1f}" height="{bh_bar}" fill="#0284c7" rx="2"/>')
        svg.append(f'  <text class="annot" x="{bx0 + w_ex + 6:.1f}" y="{yc + 16.6:.1f}" fill="#0369a1">{escape(f"{exact_v} ({exact_tag})")}</text>')

    svg.append(f'  <text class="foot" x="34" y="{H - 34}">{escape("Secondary EGZ note: DP-verified Lift Lemma witness A_6(C_6^4 + C_3) >= 116 implies s(C_6^9) >= 3041 and eta(C_6^9) >= 3036 via Bhowmick Thm 3.1")}</text>')
    svg.append(f'  <text class="foot" x="34" y="{H - 17}">{escape("(+32 vs derived 3009 baseline from Bhowmick Lem 2.2 + Thm 3.1; +96 vs Elsholtz 2945; relies on unrefereed preprints; length-3040 sequence not materialized).")}</text>')
    svg.append("</svg>")
    return "\n".join(svg)


def main():
    p1 = os.path.join(FIG_DIR, "fig1_harborth_families.png")
    p2 = os.path.join(FIG_DIR, "fig2_exponent4_landscape.png")
    s1 = render_svg_to_png(build_fig1_svg(), p1, canvas_size=1200, crop_height=760)
    s2 = render_svg_to_png(build_fig2_svg(), p2, canvas_size=1200, crop_height=790)
    print(f"Generated {p1} ({s1:,} bytes = {s1 / 1024:.1f} KB)")
    print(f"Generated {p2} ({s2:,} bytes = {s2 / 1024:.1f} KB)")
    assert s1 <= 150 * 1024, f"fig1 exceeds 150 KB: {s1}"
    assert s2 <= 150 * 1024, f"fig2 exceeds 150 KB: {s2}"


if __name__ == "__main__":
    main()
