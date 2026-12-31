#!/usr/bin/env python3
"""
Generate publication-grade PNG figures for the repository:
  1. figures/fig1_harborth_families.png
  2. figures/fig2_exponent4_landscape.png

Runs full mathematical verification of the complete release dataset before
rendering or reporting `--check-only` success, validates XML and rendered PNG
bytes strictly (CRC, chunks, tRNS, zlib, scanlines, palette, Pillow), protects
shipped immutable canonical PNGs against unintended overwrites, and publishes
atomically via bound `dir_fd` handles with rollback and exact APFS/Unicode
canonical alias normalization.
"""

import sys

sys.dont_write_bytecode = True

import math
import os
import stat
import struct
import subprocess
import tempfile
import time
import unicodedata
import xml.etree.ElementTree as ET
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple
from xml.sax.saxutils import escape
import zlib

FIG_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(FIG_DIR)
_VERIF_DIR = os.path.join(REPO_ROOT, "verification")
if _VERIF_DIR not in sys.path:
    sys.path.insert(0, _VERIF_DIR)

from release_guard import (
    CANONICAL_FIGURE_SPECS,
    IMMUTABLE_RELEASE_SHA256,
    _paeth_predictor,
    _png_chunk,
    assert_no_git_component,
    build_minimal_png,
    collect_protected_inodes,
    dumps_strict_json,
    is_git_component_name,
    is_path_inside_repo,
    open_bound_dir_fd,
    read_regular_file_bytes,
    require,
    require_strict_bool,
    require_strict_bytes,
    require_strict_finite_real,
    require_strict_int,
    require_strict_real_sequence,
    require_strict_str,
    resolve_existing_dir_path,
    resolve_output_target_path,
    sha256_hex,
    validate_png_bytes,
)
from verify_all import verify_semantic_suite

MAX_FIGURE_BYTES = 150 * 1024

FIGURE_CATALOG: Dict[int, Tuple[str, str, int, int]] = {
    1: ("figures/fig1_harborth_families.png", "fig1_harborth_families.png", 1200, 760),
    2: ("figures/fig2_exponent4_landscape.png", "fig2_exponent4_landscape.png", 1200, 790),
}


def _paeth(a: int, b: int, c: int) -> int:
    return _paeth_predictor(a, b, c)


def _folded_name_key(name: str) -> str:
    require_strict_str(name, "name")
    return unicodedata.normalize("NFD", name).casefold()


def _same_folded_name(a: str, b: str) -> bool:
    require_strict_str(a, "a")
    require_strict_str(b, "b")
    if a.casefold() == b.casefold():
        return True
    if unicodedata.normalize("NFC", a).casefold() == unicodedata.normalize("NFC", b).casefold():
        return True
    if unicodedata.normalize("NFD", a).casefold() == unicodedata.normalize("NFD", b).casefold():
        return True
    return False


def _scale_x_linear(val: Any, x_min: Any, x_max: Any, ax0: Any, aw: Any) -> float:
    v = require_strict_finite_real(val, "val")
    lo = require_strict_finite_real(x_min, "x_min")
    hi = require_strict_finite_real(x_max, "x_max")
    origin = require_strict_finite_real(ax0, "ax0")
    span = require_strict_finite_real(aw, "aw")
    require(hi > lo and span > 0.0, "Invalid linear axis range")
    return origin + (v - lo) / (hi - lo) * span


def _scale_y_log10(val: Any, y_min_log: Any, y_max_log: Any, ay0: Any, ah: Any) -> float:
    v = require_strict_finite_real(val, "val")
    require(v > 0.0, "Logarithmic scale requires positive value")
    lo = require_strict_finite_real(y_min_log, "y_min_log")
    hi = require_strict_finite_real(y_max_log, "y_max_log")
    origin = require_strict_finite_real(ay0, "ay0")
    span = require_strict_finite_real(ah, "ah")
    require(hi > lo and span > 0.0, "Invalid log axis range")
    lv = math.log10(v)
    return origin + span - (lv - lo) / (hi - lo) * span


def _validate_plot_series(vals: Any, name: str = "series") -> Tuple[float, ...]:
    """Validate numeric plot arrays strictly, rejecting bool and numpy bool_ values."""
    if type(vals) in (list, tuple):
        return require_strict_real_sequence(vals, name)
    if hasattr(vals, "tolist") and hasattr(vals, "dtype"):
        dtype_kind = getattr(vals.dtype, "kind", "")
        if dtype_kind == "b":
            raise ValueError(f"{name} must not have boolean dtype")
        seq = vals.tolist()
        if type(seq) not in (list, tuple):
            raise ValueError(f"{name} must be a 1-D numeric sequence")
        return require_strict_real_sequence(seq, name)
    raise ValueError(f"{name} must be a list, tuple, or 1-D non-boolean numeric array")


def crop_and_optimize_png_bytes(raw: bytes, crop_height: int) -> bytes:
    """
    Decode an 8-bit RGB/RGBA PNG rendered from a square SVG canvas, crop to
    `crop_height` rows, composite opaque RGB over white, and re-encode with
    zlib level 9 (adaptive Sub/Up filter).
    """
    require_strict_bytes(raw, "raw")
    require_strict_int(crop_height, "crop_height", lo=1, hi=16384)
    info = validate_png_bytes(raw)
    width = info["width"]
    height = info["height"]
    bit_depth = info["bit_depth"]
    color_type = info["color_type"]
    interlace = info["interlace"]
    require(
        bit_depth == 8 and interlace == 0 and color_type in (2, 6),
        "crop_and_optimize_png_bytes requires non-interlaced 8-bit RGB or RGBA PNG",
    )

    pos = 8
    idat = bytearray()
    while pos < len(raw):
        length = struct.unpack(">I", raw[pos : pos + 4])[0]
        ctype = raw[pos + 4 : pos + 8]
        cdata = raw[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IDAT":
            idat.extend(cdata)
        elif ctype == b"IEND":
            break

    bpp = 4 if color_type == 6 else 3
    stride = width * bpp
    decompressed = zlib.decompress(bytes(idat))
    prev = bytearray(stride)
    rgb_rows: List[bytes] = []
    idx = 0
    keep_h = min(height, crop_height)
    for _ in range(keep_h):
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
        elif ftype != 0:
            raise ValueError(f"Unsupported PNG filter type {ftype}")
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

    row_len = width * 3
    # Candidate 1: Filter 0 (None) compresses flat-color vector graphics tightly
    enc_none = bytearray()
    for rbytes in rgb_rows:
        enc_none.append(0)
        enc_none.extend(rbytes)
    comp_none = zlib.compress(bytes(enc_none), level=9)

    # Candidate 2: Adaptive Sub/Up filter
    prev_rgb = bytes(row_len)
    enc_adapt = bytearray()
    for rbytes in rgb_rows:
        f1 = bytearray(row_len)
        f1[0:3] = rbytes[0:3]
        for i in range(3, row_len):
            f1[i] = (rbytes[i] - rbytes[i - 3]) & 0xFF
        f2 = bytes((rbytes[i] - prev_rgb[i]) & 0xFF for i in range(row_len))
        s1 = sum(x if x < 128 else 256 - x for x in f1)
        s2 = sum(x if x < 128 else 256 - x for x in f2)
        if s1 <= s2:
            enc_adapt.append(1)
            enc_adapt.extend(f1)
        else:
            enc_adapt.append(2)
            enc_adapt.extend(f2)
        prev_rgb = rbytes
    comp_adapt = zlib.compress(bytes(enc_adapt), level=9)

    comp = comp_none if len(comp_none) <= len(comp_adapt) else comp_adapt
    ihdr = struct.pack(">IIBBBBB", width, keep_h, 8, 2, 0, 0, 0)
    png_out = (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"IDAT", comp)
        + _png_chunk(b"IEND", b"")
    )
    validate_png_bytes(png_out, expected_size=(width, keep_h))
    return png_out


def crop_and_optimize_png(in_path: str, out_path: str, crop_height: int) -> int:
    require_strict_str(in_path, "in_path", non_empty=True)
    require_strict_str(out_path, "out_path", non_empty=True)
    require_strict_int(crop_height, "crop_height", lo=1, hi=16384)
    raw = read_regular_file_bytes(in_path)
    png_out = crop_and_optimize_png_bytes(raw, crop_height)
    publish_atomic_batch(
        [(1, out_path, None, png_out)],
        repo_root=REPO_ROOT,
        allow_external_only=False,
    )
    return len(png_out)


def validate_svg_text(svg_text: str) -> str:
    require_strict_str(svg_text, "svg_text", non_empty=True)
    require(
        "\u2014" not in svg_text and "\u2013" not in svg_text,
        "Forbidden em/en dash in SVG text",
    )
    try:
        ET.fromstring(svg_text)
    except ET.ParseError as exc:
        raise ValueError(f"Invalid SVG XML: {exc}") from exc
    return svg_text


def render_svg_to_png_bytes(svg_text: str, canvas_size: int, crop_height: int) -> bytes:
    validate_svg_text(svg_text)
    require_strict_int(canvas_size, "canvas_size", lo=1, hi=16384)
    require_strict_int(crop_height, "crop_height", lo=1, hi=canvas_size)
    with tempfile.TemporaryDirectory() as td:
        svg_path = os.path.join(td, "chart.svg")
        with open(svg_path, "w", encoding="utf-8") as f:
            f.write(svg_text)
        proc = subprocess.run(
            ["qlmanage", "-t", "-s", str(canvas_size), "-o", td, svg_path],
            capture_output=True,
        )
        require(proc.returncode == 0, f"qlmanage failed with exit code {proc.returncode}")
        rendered = os.path.join(td, "chart.svg.png")
        raw_rendered = read_regular_file_bytes(rendered)
    png_bytes = crop_and_optimize_png_bytes(raw_rendered, crop_height)
    validate_png_bytes(png_bytes, expected_size=(canvas_size, crop_height), max_bytes=MAX_FIGURE_BYTES)
    return png_bytes


def render_svg_to_png(
    svg_text: str,
    out_png: str,
    canvas_size: int,
    crop_height: int,
    *,
    repo_root: str = REPO_ROOT,
    figure_id: int = 1,
) -> int:
    require_strict_int(figure_id, "figure_id", lo=1, hi=2)
    png_bytes = render_svg_to_png_bytes(svg_text, canvas_size, crop_height)
    publish_atomic_batch(
        [(figure_id, out_png, (canvas_size, crop_height), png_bytes)],
        repo_root=repo_root,
    )
    return len(png_bytes)


def build_fig1_svg() -> str:
    W = 1200
    H = 760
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
    svg.append('  <rect class="panel" x="34" y="76" width="1132" height="638" rx="9"/>')

    y_min_log, y_max_log = 0.52, 3.64

    def px(b: int) -> float:
        require_strict_int(b, "b", lo=1, hi=6)
        return _scale_x_linear(b, 0.8, 6.2, ax0, aw)

    def py(val: int) -> float:
        require_strict_int(val, "val", lo=1)
        return _scale_y_log10(val, y_min_log, y_max_log, ay0, ah)

    y_ticks = [5, 10, 20, 50, 100, 200, 500, 1000, 3000]
    _validate_plot_series(y_ticks, "y_ticks")
    for v in y_ticks:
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

    poly = [f"{px(b):.1f},{py(3 * (2**b) + 1):.1f}" for b in range(3, 7)] + [
        f"{px(b):.1f},{py(2**(b + 1) + 1):.1f}" for b in range(6, 2, -1)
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
        _validate_plot_series([v for _, v in pts], "curve_y")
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

    lx, ly = ax0 + 16, ay0 + 12
    svg.append(f'  <rect x="{lx}" y="{ly}" width="435" height="136" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" rx="7"/>')
    for idx, (name, _, col, dash, _) in enumerate(curves):
        yy = ly + 23 + idx * 23.5
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ""
        svg.append(f'  <line x1="{lx+14}" y1="{yy-4}" x2="{lx+46}" y2="{yy-4}" stroke="{col}" stroke-width="2.6"{dash_attr}/>')
        svg.append(f'  <text class="legend" x="{lx+55}" y="{yy}">{escape(name)}</text>')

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
    return validate_svg_text("\n".join(svg))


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
    _validate_plot_series([g[1] for g in groups], "exact_v")
    _validate_plot_series([g[2] for g in groups], "thm3_v")
    _validate_plot_series([g[3] for g in groups], "prior_v")
    max_x = 126.0

    def px(val: int) -> float:
        require_strict_int(val, "val", lo=0)
        return _scale_x_linear(val, 0.0, max_x, bx0, bw)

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
    return validate_svg_text("\n".join(svg))


# ---------------------------------------------------------------------------
# Atomic multi-figure batch preflight, canonical protection, alias normalization
# ---------------------------------------------------------------------------


def _collect_protected_inodes_excluding_canonical(
    repo_resolved: str,
    canonical_rel: Optional[str],
) -> Set[Tuple[int, int]]:
    """
    Collect all (st_dev, st_ino) inside repo_resolved (including .git/).
    When canonical_rel is provided (for an in-repo canonical figure publish),
    exclude ONLY the inode belonging exclusively to that canonical figure entry
    in figures/ (never excluding any inode shared with another repo file).
    """
    all_inodes = collect_protected_inodes(repo_resolved)
    if canonical_rel is None:
        return all_inodes

    fig_dir = os.path.join(repo_resolved, "figures")
    target_base = os.path.basename(canonical_rel)
    other_inodes: Set[Tuple[int, int]] = set()
    rst = os.lstat(repo_resolved)
    other_inodes.add((rst.st_dev, rst.st_ino))

    for dirpath, dirnames, filenames in os.walk(repo_resolved, topdown=True, followlinks=False):
        in_fig_dir = os.path.normpath(dirpath) == os.path.normpath(fig_dir)
        for d in dirnames:
            st = os.lstat(os.path.join(dirpath, d))
            other_inodes.add((st.st_dev, st.st_ino))
        for fn in filenames:
            if in_fig_dir and _same_folded_name(fn, target_base):
                continue
            st = os.lstat(os.path.join(dirpath, fn))
            other_inodes.add((st.st_dev, st.st_ino))
    return other_inodes


def _preflight_targets(
    target_specs: Sequence[Tuple[int, str, Optional[Tuple[int, int]]]],
    repo_root: str,
    *,
    allow_external_only: bool = False,
) -> List[Dict[str, Any]]:
    """
    Validate and pre-bind ALL target parent directories via O_RDONLY|O_DIRECTORY|O_NOFOLLOW
    BEFORE creating or modifying ANY file. Rejects symlinks, trailing '/' or '/.',
    in-repo/external .git/.GIT components (ancestor or tail), unauthorized in-repo paths,
    non-regular existing targets, and hardlinks to protected repository inodes.
    """
    repo_resolved = resolve_existing_dir_path(repo_root)
    fig_dir_resolved = resolve_existing_dir_path(os.path.join(repo_resolved, "figures"))
    fig_dir_st = os.lstat(fig_dir_resolved)
    fig_dir_id = (fig_dir_st.st_dev, fig_dir_st.st_ino)
    all_protected = collect_protected_inodes(repo_resolved)

    bindings: List[Dict[str, Any]] = []
    seen_targets: Set[Tuple[Tuple[int, int], str]] = set()
    try:
        for figure_id, raw_target_path, expected_size in target_specs:
            require_strict_int(figure_id, "figure_id", lo=1, hi=2)
            require_strict_str(raw_target_path, "raw_target_path", non_empty=True)
            canonical_rel, canonical_name, _, _ = FIGURE_CATALOG[figure_id]

            parent_dir, basename = resolve_output_target_path(raw_target_path)
            full_target = os.path.join(parent_dir, basename)
            assert_no_git_component(raw_target_path, full_target)

            dir_fd, bound_dir_id = open_bound_dir_fd(parent_dir)
            try:
                # Reject if basename itself matches .git/.GIT
                if is_git_component_name(basename):
                    raise ValueError(f"Target filename touches forbidden .git component: {basename!r}")

                in_repo = is_path_inside_repo(parent_dir, repo_resolved)
                if in_repo:
                    if allow_external_only:
                        raise ValueError("Target path inside repository is not permitted here")
                    if bound_dir_id != fig_dir_id or basename != canonical_name:
                        raise ValueError(
                            f"Refusing to write to unauthorized in-repository path {full_target!r}; "
                            "only canonical figure targets in figures/ or external --output-dir/-o paths are allowed"
                        )
                    disallowed_inodes = _collect_protected_inodes_excluding_canonical(
                        repo_resolved, canonical_rel
                    )
                    is_canonical_in_repo = True
                else:
                    disallowed_inodes = all_protected
                    is_canonical_in_repo = False

                target_key = (bound_dir_id, _folded_name_key(basename))
                if target_key in seen_targets:
                    raise ValueError(f"Duplicate/colliding output target in batch: {raw_target_path!r}")
                seen_targets.add(target_key)

                # Inspect existing directory entries matching basename (exact or folded alias)
                for entry_name in os.listdir(dir_fd):
                    if _same_folded_name(entry_name, basename):
                        st_e = os.lstat(entry_name, dir_fd=dir_fd)
                        if stat.S_ISLNK(st_e.st_mode):
                            raise ValueError(f"Refusing to overwrite symlink target: {entry_name!r}")
                        if not stat.S_ISREG(st_e.st_mode):
                            raise ValueError(f"Refusing to overwrite non-regular target: {entry_name!r}")
                        eid = (st_e.st_dev, st_e.st_ino)
                        if eid in disallowed_inodes:
                            raise ValueError(
                                f"Refusing to overwrite target hardlinked to protected repository file: {full_target!r}"
                            )

                bindings.append(
                    {
                        "figure_id": figure_id,
                        "raw_path": raw_target_path,
                        "parent_dir": parent_dir,
                        "basename": basename,
                        "full_path": full_target,
                        "dir_fd": dir_fd,
                        "bound_dir_id": bound_dir_id,
                        "expected_size": expected_size,
                        "is_canonical_in_repo": is_canonical_in_repo,
                        "canonical_rel": canonical_rel,
                        "disallowed_inodes": disallowed_inodes,
                    }
                )
            except Exception:
                os.close(dir_fd)
                raise
    except Exception:
        for b in bindings:
            os.close(b["dir_fd"])
        raise

    return bindings


def publish_atomic_batch(
    items: Sequence[Tuple[int, str, Optional[Tuple[int, int]], bytes]],
    *,
    repo_root: str = REPO_ROOT,
    allow_external_only: bool = False,
    _fail_after_publish_index: Optional[int] = None,
) -> List[Dict[str, Any]]:
    """
    Atomically publish a batch of rendered PNG payloads:
      1. Preflight & pre-bind ALL target parent dir_fds BEFORE creating/modifying any file.
      2. Validate ALL PNG payloads structurally + Pillow + size limits.
      3. Enforce immutable canonical PNG protection BEFORE publishing any file.
      4. Stage temp files in each bound dir_fd, normalize APFS/Unicode aliases by moving
         existing matching entries to backups before os.replace, verify exact filename in
         os.listdir(dir_fd) with zero residual aliases, roll back on any failure, then unlink backups.
    """
    require_strict_bool(allow_external_only, "allow_external_only")
    if _fail_after_publish_index is not None:
        require_strict_int(_fail_after_publish_index, "_fail_after_publish_index", lo=0)

    target_specs = [(fid, raw_p, exp_sz) for fid, raw_p, exp_sz, _ in items]
    bindings = _preflight_targets(target_specs, repo_root, allow_external_only=allow_external_only)

    staged_tmps: List[Tuple[int, str]] = []
    exact_backups: Dict[Tuple[int, str], str] = {}
    moved_backups: List[Tuple[int, str, str]] = []
    published_names: List[Tuple[int, str]] = []

    try:
        # Validate every PNG payload and check canonical SHA-256 protection BEFORE any file write
        validated_payloads: List[Tuple[Dict[str, Any], bytes, str]] = []
        for binding, (_, _, exp_sz, payload) in zip(bindings, items):
            require_strict_bytes(payload, "payload")
            validate_png_bytes(payload, expected_size=exp_sz, max_bytes=MAX_FIGURE_BYTES)
            digest = sha256_hex(payload)
            if binding["is_canonical_in_repo"]:
                pinned = IMMUTABLE_RELEASE_SHA256[binding["canonical_rel"]]
                if digest != pinned:
                    raise ValueError(
                        f"Refusing to overwrite immutable canonical figure {binding['canonical_rel']}: "
                        f"rendered SHA-256 ({digest}) differs from pinned canonical SHA-256 ({pinned}). "
                        "Use --output-dir or -o pointing outside the repository to write regenerated figures."
                    )
            validated_payloads.append((binding, payload, digest))

        # Phase 1: Stage all temp files inside their bound dir_fds
        pid = os.getpid()
        stamp = time.time_ns()
        staged_plan: List[Tuple[Dict[str, Any], str, str, int]] = []
        for idx, (binding, payload, digest) in enumerate(validated_payloads):
            dir_fd = binding["dir_fd"]
            basename = binding["basename"]
            tmp_name = f".tmp.{pid}.{stamp}.{idx}.{basename}"
            fd = os.open(
                tmp_name,
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0),
                0o644,
                dir_fd=dir_fd,
            )
            # Record immediately after O_CREAT | O_EXCL so any write/fsync error cleans up tmp_name
            staged_tmps.append((dir_fd, tmp_name))
            try:
                view = memoryview(payload)
                written = 0
                while written < len(payload):
                    n = os.write(fd, view[written:])
                    require(n > 0, "Short write while staging PNG")
                    written += n
                os.fsync(fd)
            finally:
                os.close(fd)
            staged_plan.append((binding, tmp_name, digest, len(payload)))

        # Phase 1b: Prepare ALL required original-inode hardlink backups BEFORE the first swap.
        # If exact original-inode backup cannot be created (e.g., hardlinks unsupported or ENOSPC),
        # abort cleanly before modifying any destination file.
        for idx, (binding, _, _, _) in enumerate(staged_plan):
            dir_fd = binding["dir_fd"]
            basename = binding["basename"]
            disallowed = binding["disallowed_inodes"]

            st_dir_now = os.fstat(dir_fd)
            require(
                (st_dir_now.st_dev, st_dir_now.st_ino) == binding["bound_dir_id"],
                "Bound output directory identity changed before backup",
            )
            if basename in os.listdir(dir_fd):
                st_e = os.lstat(basename, dir_fd=dir_fd)
                require(
                    (not stat.S_ISLNK(st_e.st_mode)) and stat.S_ISREG(st_e.st_mode),
                    f"Existing target changed to non-regular entry: {basename!r}",
                )
                require(
                    (st_e.st_dev, st_e.st_ino) not in disallowed,
                    f"Existing target changed to protected inode: {basename!r}",
                )
                bak_name = f".bak.{pid}.{stamp}.{idx}.0.{basename}"
                os.link(basename, bak_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                exact_backups[(dir_fd, basename)] = bak_name

        # Phase 2: Move away mismatched-case/Unicode aliases, replace atomically, verify exact filename
        results: List[Dict[str, Any]] = []
        for idx, (binding, tmp_name, digest, nbytes) in enumerate(staged_plan):
            dir_fd = binding["dir_fd"]
            basename = binding["basename"]
            disallowed = binding["disallowed_inodes"]

            st_dir_now = os.fstat(dir_fd)
            require(
                (st_dir_now.st_dev, st_dir_now.st_ino) == binding["bound_dir_id"],
                "Bound output directory identity changed before publish",
            )

            matching = [
                e for e in sorted(os.listdir(dir_fd))
                if not e.startswith(f".tmp.{pid}.{stamp}.")
                and not e.startswith(f".bak.{pid}.{stamp}.")
                and _same_folded_name(e, basename)
            ]
            for j, existing_name in enumerate(matching):
                st_e = os.lstat(existing_name, dir_fd=dir_fd)
                require(
                    (not stat.S_ISLNK(st_e.st_mode)) and stat.S_ISREG(st_e.st_mode),
                    f"Existing target changed to non-regular entry: {existing_name!r}",
                )
                require(
                    (st_e.st_dev, st_e.st_ino) not in disallowed,
                    f"Existing target changed to protected inode: {existing_name!r}",
                )
                if existing_name != basename:
                    bak_name = f".bak.{pid}.{stamp}.{idx}.{j + 1}.{basename}"
                    os.replace(existing_name, bak_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                    moved_backups.append((dir_fd, bak_name, existing_name))

            # Atomic publish of exact canonical filename
            os.replace(tmp_name, basename, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
            staged_tmps.remove((dir_fd, tmp_name))
            published_names.append((dir_fd, basename))

            # Verify exact filename is stored in dir_fd with zero residual case/Unicode aliases
            after_entries = os.listdir(dir_fd)
            require(
                basename in after_entries,
                f"Published filename {basename!r} not found verbatim in directory listing",
            )
            residuals = [
                e for e in after_entries
                if e != basename
                and not e.startswith(f".bak.{pid}.{stamp}.")
                and not e.startswith(f".tmp.{pid}.{stamp}.")
                and _same_folded_name(e, basename)
            ]
            require(len(residuals) == 0, f"Residual case/Unicode alias entries remain: {residuals!r}")

            results.append(
                {
                    "figure_id": binding["figure_id"],
                    "path": binding["full_path"],
                    "bytes": nbytes,
                    "sha256": digest,
                }
            )

            if _fail_after_publish_index is not None and idx == _fail_after_publish_index:
                raise RuntimeError("Injected post-publish failure for rollback test")

        # Phase 3: Commit (unlink backups)
        for (dir_fd, _), bak_name in list(exact_backups.items()):
            try:
                os.unlink(bak_name, dir_fd=dir_fd)
            except OSError:
                pass
        exact_backups.clear()
        for dir_fd, bak_name, _ in moved_backups:
            try:
                os.unlink(bak_name, dir_fd=dir_fd)
            except OSError:
                pass
        moved_backups.clear()
        return results

    except Exception as orig_exc:
        rollback_errors: List[str] = []
        # Roll back all staged temp files, newly published files, and backups
        for dir_fd, tmp_name in reversed(staged_tmps):
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError as rerr:
                rollback_errors.append(f"unlink temp {tmp_name}: {rerr}")
        for dir_fd, pub_name in reversed(published_names):
            bak_name = exact_backups.pop((dir_fd, pub_name), None)
            if bak_name is not None:
                try:
                    os.replace(bak_name, pub_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                except OSError as rerr:
                    rollback_errors.append(f"restore {pub_name} from {bak_name}: {rerr}")
            else:
                try:
                    os.unlink(pub_name, dir_fd=dir_fd)
                except OSError as rerr:
                    rollback_errors.append(f"unlink uncommitted {pub_name}: {rerr}")
        for (dir_fd, _), bak_name in list(exact_backups.items()):
            try:
                os.unlink(bak_name, dir_fd=dir_fd)
            except OSError as rerr:
                rollback_errors.append(f"unlink unused backup {bak_name}: {rerr}")
        for dir_fd, bak_name, orig_name in reversed(moved_backups):
            try:
                os.replace(bak_name, orig_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
            except OSError as rerr:
                rollback_errors.append(f"restore alias {orig_name} from {bak_name}: {rerr}")
        if rollback_errors:
            raise OSError(
                f"Batch publication failed ({orig_exc}); rollback errors: {'; '.join(rollback_errors)}"
            ) from orig_exc
        raise
    finally:
        for b in bindings:
            os.close(b["dir_fd"])


def verify_complete_release_inputs(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
) -> Dict[str, Any]:
    """Run FULL mathematical verification AND pinned input digest checks before rendering or --check-only."""
    root = resolve_existing_dir_path(repo_root)
    cache = {} if bytes_cache is None else bytes_cache
    sem = verify_semantic_suite(root, bytes_cache=cache, quiet=True)
    png_rels = set(CANONICAL_FIGURE_SPECS.keys())
    for rel, expected_sha in sorted(IMMUTABLE_RELEASE_SHA256.items()):
        if rel in png_rels:
            continue
        raw = read_regular_file_bytes(os.path.join(root, rel), bytes_cache=cache)
        if sha256_hex(raw) != expected_sha:
            raise ValueError(f"Pinned immutable input SHA-256 mismatch for {rel}")
    return sem


def run_check_only(repo_root: str = REPO_ROOT) -> Dict[str, Any]:
    """Verify full release math inputs, SVGs, and shipped canonical PNGs without writing any files."""
    root = resolve_existing_dir_path(repo_root)
    bytes_cache: Dict[str, bytes] = {}
    verify_complete_release_inputs(root, bytes_cache=bytes_cache)

    svg1 = build_fig1_svg()
    svg2 = build_fig2_svg()
    require(len(svg1) > 0 and len(svg2) > 0, "Empty SVG generated")

    checked: Dict[str, Any] = {}
    for _, (rel_path, _, exp_w, exp_h) in sorted(FIGURE_CATALOG.items()):
        full = os.path.join(root, *rel_path.split("/"))
        raw = read_regular_file_bytes(full, bytes_cache=bytes_cache)
        actual_sha = sha256_hex(raw)
        pinned_sha = IMMUTABLE_RELEASE_SHA256[rel_path]
        require(actual_sha == pinned_sha, f"Shipped figure SHA-256 mismatch for {rel_path}")
        info = validate_png_bytes(raw, expected_size=(exp_w, exp_h), max_bytes=MAX_FIGURE_BYTES)
        checked[rel_path] = {"sha256": actual_sha, "size": [info["width"], info["height"]], "bytes": info["bytes"]}

    return {"check_only": "PASS", "figures": checked}


def _resolve_or_prepare_output_dir(raw_output_dir: str, repo_root: str) -> Tuple[str, bool]:
    """
    Resolve an existing output directory, or validate and prepare a new leaf
    directory outside the repository (rejecting symlinks, .git/.GIT, and non-dirs).
    Returns (resolved_dir_path, created_new).
    """
    require_strict_str(raw_output_dir, "output_dir", non_empty=True)
    assert_no_git_component(raw_output_dir, raw_output_dir)
    try:
        resolved = resolve_existing_dir_path(raw_output_dir)
    except ValueError:
        stripped = raw_output_dir[:-1] if raw_output_dir.endswith("/") and raw_output_dir != "/" else raw_output_dir
        parent_dir, leaf = resolve_output_target_path(stripped)
        full_new = os.path.join(parent_dir, leaf)
        assert_no_git_component(raw_output_dir, full_new)
        if is_path_inside_repo(parent_dir, repo_root):
            raise ValueError(f"Refusing to create directory inside repository: {full_new!r}")
        # Ensure leaf does not already exist as a non-directory or symlink
        try:
            st = os.lstat(full_new)
        except FileNotFoundError:
            pass
        else:
            raise ValueError(f"Output directory path already exists as non-directory: {full_new!r} (mode={oct(st.st_mode)})")
        dir_fd, _ = open_bound_dir_fd(parent_dir)
        try:
            os.mkdir(leaf, 0o755, dir_fd=dir_fd)
        finally:
            os.close(dir_fd)
        return resolve_existing_dir_path(full_new), True
    assert_no_git_component(raw_output_dir, resolved)
    return resolved, False


def generate_figures(
    *,
    output_dir: Optional[str] = None,
    output_file: Optional[str] = None,
    figure_id: Optional[int] = None,
    repo_root: str = REPO_ROOT,
    _renderer: Optional[Callable[[str, int, int], bytes]] = None,
) -> List[Dict[str, Any]]:
    """
    Generate figure PNG(s) with preflight binding, full release mathematical verification,
    PNG validation, immutable canonical protection, and atomic publication.
    """
    root = resolve_existing_dir_path(repo_root)
    if output_dir is not None and output_file is not None:
        raise ValueError("Cannot specify both --output-dir and -o/--output")

    render_fn = render_svg_to_png_bytes if _renderer is None else _renderer
    created_out_dir: Optional[str] = None

    try:
        if output_file is not None:
            require_strict_str(output_file, "output_file", non_empty=True)
            if figure_id is None:
                tail = output_file.rsplit("/", 1)[-1]
                fid = 2 if _same_folded_name(tail, "fig2_exponent4_landscape.png") else 1
            else:
                fid = require_strict_int(figure_id, "figure_id", lo=1, hi=2)
            _, _, w, h = FIGURE_CATALOG[fid]
            plan = [(fid, output_file, (w, h))]
        else:
            if figure_id is not None:
                raise ValueError("--figure may only be used together with -o/--output")
            if output_dir is None:
                out_base = os.path.join(root, "figures")
            else:
                out_base, created = _resolve_or_prepare_output_dir(output_dir, root)
                if created:
                    created_out_dir = out_base
            plan = [
                (fid, os.path.join(out_base, fname), (w, h))
                for fid, (_, fname, w, h) in sorted(FIGURE_CATALOG.items())
            ]

        # Step 1: Atomic multi-figure preflight BEFORE mathematical work or any file write
        preflight_bindings = _preflight_targets(plan, root)
        for b in preflight_bindings:
            os.close(b["dir_fd"])

        # Step 2: FULL mathematical verification of complete release inputs BEFORE rendering
        bytes_cache: Dict[str, bytes] = {}
        verify_complete_release_inputs(root, bytes_cache=bytes_cache)

        # Step 3: Build SVGs, render, and validate PNG bytes
        items_to_publish: List[Tuple[int, str, Optional[Tuple[int, int]], bytes]] = []
        for fid, raw_target, (w, h) in plan:
            svg_text = build_fig1_svg() if fid == 1 else build_fig2_svg()
            png_bytes = render_fn(svg_text, w, h)
            validate_png_bytes(png_bytes, expected_size=(w, h), max_bytes=MAX_FIGURE_BYTES)
            items_to_publish.append((fid, raw_target, (w, h), png_bytes))

        # Step 4: Atomic batch publish (enforces canonical protection, alias normalization, rollback)
        return publish_atomic_batch(items_to_publish, repo_root=root)
    except Exception:
        if created_out_dir is not None:
            try:
                os.rmdir(created_out_dir)
            except OSError:
                pass
        raise


def run_selftest() -> Dict[str, Any]:
    """Run always-on self-tests without touching any repository files."""
    # 1. Strict numeric/array rejections (bool, np.bool_, NaN, Inf)
    for fn in (
        lambda: _paeth(True, 0, 0),
        lambda: _paeth(0, 1.0, 0),
        lambda: _scale_x_linear(True, 0, 10, 0, 100),
        lambda: _scale_y_log10(False, 0, 2, 0, 100),
        lambda: _scale_y_log10(float("nan"), 0, 2, 0, 100),
        lambda: _validate_plot_series([False, True]),
        lambda: crop_and_optimize_png_bytes(b"notpng", True),
    ):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise ValueError("Figure math/PNG helper strict type check failed")

    try:
        import numpy as np  # type: ignore
    except ImportError:
        pass
    else:
        for bad_arr in (np.array([False, True]), [np.bool_(True)]):
            try:
                _validate_plot_series(bad_arr)
            except ValueError:
                pass
            else:
                raise ValueError("numpy bool array/scalar was not rejected")

    # 2. SVG XML & dash checks
    build_fig1_svg()
    build_fig2_svg()
    for bad_svg in ("<svg>\u2014</svg>", "<svg>\u2013</svg>", "<svg><unclosed></svg>"):
        try:
            validate_svg_text(bad_svg)
        except ValueError:
            pass
        else:
            raise ValueError("Invalid SVG was not rejected")

    # 3. External .git/.GIT blocking, hardlink preflight guard, rollback, and alias normalization
    mini_png = build_minimal_png(4, 4, bit_depth=8, color_type=2)
    with tempfile.TemporaryDirectory() as td:
        git_lower = os.path.join(td, ".git")
        git_upper = os.path.join(td, ".GIT")
        os.makedirs(git_lower, exist_ok=True)
        for bad_target in (
            os.path.join(git_lower, "fig.png"),
            os.path.join(git_upper, "fig.png"),
            git_lower,
            git_upper,
            os.path.join(td, "fig.png") + "/",
            os.path.join(td, "fig.png") + "/.",
        ):
            try:
                publish_atomic_batch([(1, bad_target, (4, 4), mini_png)], repo_root=REPO_ROOT)
            except ValueError:
                pass
            else:
                raise ValueError(f"Bad output target was not rejected: {bad_target!r}")

        # Atomic multi-figure preflight with hardlinked 2nd target -> zero partial writes
        out_dir = os.path.join(td, "batch_hl")
        os.makedirs(out_dir, exist_ok=True)
        t1 = os.path.join(out_dir, "fig1_harborth_families.png")
        t2 = os.path.join(out_dir, "fig2_exponent4_landscape.png")
        os.link(os.path.join(REPO_ROOT, "LICENSE"), t2)
        try:
            publish_atomic_batch(
                [(1, t1, (4, 4), mini_png), (2, t2, (4, 4), mini_png)],
                repo_root=REPO_ROOT,
            )
        except ValueError:
            pass
        else:
            raise ValueError("Hardlinked 2nd target was not rejected")
        require(not os.path.exists(t1), "Partial write occurred when 2nd target failed preflight")

        # Rollback on unexpected post-publish failure
        rb_dir = os.path.join(td, "rollback")
        os.makedirs(rb_dir, exist_ok=True)
        r1 = os.path.join(rb_dir, "fig1_harborth_families.png")
        r2 = os.path.join(rb_dir, "fig2_exponent4_landscape.png")
        try:
            publish_atomic_batch(
                [(1, r1, (4, 4), mini_png), (2, r2, (4, 4), mini_png)],
                repo_root=REPO_ROOT,
                _fail_after_publish_index=0,
            )
        except RuntimeError:
            pass
        else:
            raise ValueError("Injected rollback failure did not raise")
        require(not os.path.exists(r1) and not os.path.exists(r2), "Rollback left partial outputs behind")

        # Exact alias normalization on mixed-case existing file
        al_dir = os.path.join(td, "alias_norm")
        os.makedirs(al_dir, exist_ok=True)
        with open(os.path.join(al_dir, "FIG1_HARBORTH_FAMILIES.PNG"), "wb") as f:
            f.write(mini_png)
        publish_atomic_batch(
            [(1, os.path.join(al_dir, "fig1_harborth_families.png"), (4, 4), mini_png)],
            repo_root=REPO_ROOT,
        )
        entries = os.listdir(al_dir)
        require(entries == ["fig1_harborth_families.png"], f"Alias normalization failed: {entries!r}")

    return {"selftest": "PASS", "checks": 20}


def _parse_cli_args(args: List[str]) -> Dict[str, Any]:
    """Parse CLI args while preserving raw str paths verbatim (no Path coercion)."""
    parsed: Dict[str, Any] = {
        "check_only": False,
        "selftest": False,
        "output_dir": None,
        "output": None,
        "figure": None,
        "repo_root": REPO_ROOT,
    }
    i = 0
    while i < len(args):
        tok = args[i]
        if tok == "--check-only":
            parsed["check_only"] = True
            i += 1
        elif tok == "--selftest":
            parsed["selftest"] = True
            i += 1
        elif tok == "--output-dir":
            if i + 1 >= len(args):
                raise ValueError("--output-dir requires a directory argument")
            parsed["output_dir"] = args[i + 1]
            i += 2
        elif tok.startswith("--output-dir="):
            parsed["output_dir"] = tok.split("=", 1)[1]
            i += 1
        elif tok in ("-o", "--output"):
            if i + 1 >= len(args):
                raise ValueError(f"{tok} requires a file path argument")
            parsed["output"] = args[i + 1]
            i += 2
        elif tok.startswith("--output="):
            parsed["output"] = tok.split("=", 1)[1]
            i += 1
        elif tok == "--figure":
            if i + 1 >= len(args):
                raise ValueError("--figure requires 1 or 2")
            fraw = args[i + 1]
            if fraw not in ("1", "2"):
                raise ValueError("--figure must be 1 or 2")
            parsed["figure"] = int(fraw)
            i += 2
        elif tok.startswith("--figure="):
            fraw = tok.split("=", 1)[1]
            if fraw not in ("1", "2"):
                raise ValueError("--figure must be 1 or 2")
            parsed["figure"] = int(fraw)
            i += 1
        elif tok == "--repo-root":
            if i + 1 >= len(args):
                raise ValueError("--repo-root requires a directory argument")
            parsed["repo_root"] = args[i + 1]
            i += 2
        elif tok.startswith("--repo-root="):
            parsed["repo_root"] = tok.split("=", 1)[1]
            i += 1
        else:
            raise ValueError(f"Unknown CLI argument: {tok!r}")
    return parsed


def main(argv: Optional[List[str]] = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    try:
        opts = _parse_cli_args(args)
    except ValueError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        print(
            "Usage: generate_figures.py [--check-only | --selftest | --output-dir DIR | -o PATH [--figure 1|2]] [--repo-root DIR]",
            file=sys.stderr,
        )
        return 2

    if opts["selftest"]:
        if opts["check_only"] or opts["output_dir"] is not None or opts["output"] is not None:
            print("Error: --selftest cannot be combined with other action flags", file=sys.stderr)
            return 2
        res = run_selftest()
        print(dumps_strict_json(res, indent=2))
        return 0

    if opts["check_only"]:
        if opts["output_dir"] is not None or opts["output"] is not None:
            print("Error: --check-only cannot be combined with --output-dir or -o/--output", file=sys.stderr)
            return 2
        res = run_check_only(repo_root=opts["repo_root"])
        print(dumps_strict_json(res, indent=2))
        return 0

    published = generate_figures(
        output_dir=opts["output_dir"],
        output_file=opts["output"],
        figure_id=opts["figure"],
        repo_root=opts["repo_root"],
    )
    for item in published:
        print(f"Generated {item['path']} ({item['bytes']:,} bytes = {item['bytes'] / 1024:.1f} KB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
