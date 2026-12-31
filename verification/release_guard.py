#!/usr/bin/env python3
"""
Pure-stdlib runtime guard, strict I/O, path resolver, strict JSON/CSV parsers,
full PNG structural/semantic validator, and repository/.git integrity helpers.
"""

import sys

sys.dont_write_bytecode = True

import csv
import hashlib
import io
import json
import math
import os
import re
import stat
import struct
import unicodedata
import zlib
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

# ---------------------------------------------------------------------------
# Pinned immutable release files (43 files; never altered in v1.0.1)
# ---------------------------------------------------------------------------

IMMUTABLE_RELEASE_SHA256: Dict[str, str] = {
    ".gitignore": "a724936d500e7c6a276df726a8731d27df99a1cd5d260bc4631dcfa205ea8eb8",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "7cb3721bea804aef26903380e2408487c11ffbc7892af6ce625a009f9a1c352a",
    "certificates/g_C2_2_C4_2_K13_B1.cnf": "f7dacf871b6c14b04d66e4cbf5c22bf746a250877ccbb1b1de1be9ce6c4ca45c",
    "certificates/g_C2_2_C4_2_K13_B1.lrat.gz": "df5e26921afd99d6ec61891421ad1fcd2990c663fbf80543d794fc56efff0d3a",
    "certificates/g_C2_2_C4_2_K13_B2.cnf": "90d2a0b17c106a47fdfd5451e95779ce715828b22c044ff0df1420a082135d79",
    "certificates/g_C2_2_C4_2_K13_B2.lrat.gz": "61a9fae93a1720aeb9eb215eea22c0795e27e43d88b1adae5225ac1f611f5610",
    "certificates/g_C2_2_C4_2_K13_B3.cnf": "fb0084ccac9ce039c307fbe68633b43e2e078b5b60b61ba3a26ab565ab7456ac",
    "certificates/g_C2_2_C4_2_K13_B3.lrat.gz": "a3d67aeebe01665a302784128fce8a3910438c888c81b36b09c759976ed5516a",
    "certificates/g_C2_2_C4_K7.cnf": "25f21191b882dd3478c8a9560d3ca3227af48da1afe401c9ddb9ead529146164",
    "certificates/g_C2_2_C4_K7.lrat.gz": "381ef37149addcd05045121eee2035b4c2bdb5bc1d00cf4aa1c84386b548122d",
    "certificates/g_C2_3_C4_K9.cnf": "95ac60e7fdb5c42e290730d0482628357c157ffa169e9b00c0a1e1bab76d5d92",
    "certificates/g_C2_3_C4_K9.lrat.gz": "2cd92254e4e336438dcf66cfc509357fd4f14a42b7db3a373f70906629b379ec",
    "certificates/g_C2_4_C4_K13_B1.cnf": "20aca12da3cf0e8e5a347bfe20ab73d83d19085e6d584d1a0d4308e213d03d35",
    "certificates/g_C2_4_C4_K13_B1.lrat.gz": "00f1167cd5659cac313d0879bcbd5fb08142ba0802f9e3a957c3f419253fcae9",
    "certificates/g_C2_4_C4_K13_B2.cnf": "e3a4ff2423f01e16d1498fe84a4a0bb3f43cf1cf6b133a66005b9364d413938c",
    "certificates/g_C2_4_C4_K13_B2.lrat.gz": "683bb8fedf86e861dbd0523937f11eb638a61fc81bbab233912e7d7b1d11e68d",
    "certificates/g_C2_C4_2_K11.cnf": "c742077b84f7d2a107addaa48e2e7414f74977b191bb0c95e168d9089657ce4a",
    "certificates/g_C2_C4_2_K11.lrat.gz": "cc83f9531a2804b0d47aacdffbe6f430f636c3894241fd6cb6357c75f22b7580",
    "certificates/g_C4_3_K17_B1.cnf": "651f87414b4357ae485bc2efc8f4daca5f6628f92336c098ad7c9bb8caaedcd1",
    "certificates/g_C4_3_K17_B1.lrat.gz": "d25de101c64bcff3ded42347a75c15356c6eb061de7fb668e7a441a1b0e843cf",
    "certificates/g_C4_3_K17_B2.cnf": "c4a3002df2a01d7bf1fbc10ad872f818e3a628f5b018df34252390f9413c25ff",
    "certificates/g_C4_3_K17_B2.lrat.gz": "4743d34c38288980aaf45a5b0017676a01584e7da50e71cd18c896a40df72909",
    "certificates/manifest.json": "3853fb49d333b64c91686457a6028c22321184c43075af8a848b4fed248d4fa2",
    "data/dead_end_ledger.csv": "c1168e6636b800a9409f253949dc364e94aff2c401837e8c56d9d0f805bea64f",
    "data/records.csv": "8126437521a9b546843fccfc004727b3f24fbc205cef89b3cfa9953e4ca6f0bc",
    "data/sources.md": "fc5229c6b1b7a405dc0b925675537a10c789ec366e023955235177f95c23a26d",
    "figures/fig1_harborth_families.png": "c7f90b00f085b4940812c4e576d577289a1139feefca7a4f64415839fe0d0e57",
    "figures/fig2_exponent4_landscape.png": "715a363645ad16e3e86e4f112521f7b8b85cbae03091d2b1dde3913f1856631b",
    "paper/MANUSCRIPT.md": "86ce82f6f9bef99533101d3f7035485a76ee0db5aad634028a8d02b8b161acae",
    "witnesses/egz_C6_4_C3_len116.json": "515e99b6e53d7af86fce0aa01b513d436b4ac442bfc1468388025573afe4d123",
    "witnesses/harborth_C2_2_C4_2_size12.json": "df89656f39096af3df89662b863ccff1697dc390b7f1f0c503526ec5d2e80849",
    "witnesses/harborth_C2_2_C4_size6.json": "018466a0c63961962295edb457d002e12a2a7bf33b94bbe4af79b1d1e0c8267f",
    "witnesses/harborth_C2_3_C4_size8.json": "80795203a0327eee4b00aa90c1be9e1f0e7ea50effc3d16330c0fc84e7b97741",
    "witnesses/harborth_C2_4_C4_size12.json": "6aa3382d2c8f01441564faf409a0a34ff0255dc9c4257fd7a7b0f36bb6064812",
    "witnesses/harborth_C2_C4_1_size5.json": "4f0f9363c55f9614af8aeb5eb0cd515ceee6bbc619a8ce3855ab45d1e30b7c52",
    "witnesses/harborth_C2_C4_2_size10.json": "3b63184085a32c4f08df3b0aac182104c453140065d04526a7dcc9970cd9bd64",
    "witnesses/harborth_C2_C4_3_size20.json": "f7f230dda874d6a71f36f3238f019ebbbdc217b8eb290c4a915c80b39becb874",
    "witnesses/harborth_C2_C4_4_size40.json": "a9746655d0686b3b7ff57d08571111154312d30b7a6c228b55f82d6cb480a90c",
    "witnesses/harborth_C4_2_size8.json": "241d2ba46c0135aafc529952e3e903255568d8d350f7820c5eb1ccc316fa77b0",
    "witnesses/harborth_C4_3_size16.json": "aa28a94fa0fd0781598872d1725cd0e79c5c91569f289a7e1f7bf2bcfb41d072",
    "witnesses/harborth_C4_4_size32.json": "dc4d0e1a48c7e7a2d4a4ad72649d70a1acca460193b8fa84a2532969d2865122",
    "witnesses/harborth_C4_5_size64.json": "c24e843542b62ba60f4ae9955cafab9376b9dfa6fb227d6daee268cc00058fc5",
}

MUTABLE_TRACKED_FILES: Tuple[str, ...] = (
    ".zenodo.json",
    "figures/generate_figures.py",
    "verification/generate_harborth_exp4.py",
    "verification/release_guard.py",
    "verification/verify_all.py",
    "verification/verify_lrat.py",
    "verification/verify_witnesses.py",
)

EXPECTED_SHA256SUMS_FILES: Tuple[str, ...] = tuple(
    sorted(set(IMMUTABLE_RELEASE_SHA256.keys()) | set(MUTABLE_TRACKED_FILES))
)

EXPECTED_REPO_FILES: Tuple[str, ...] = tuple(
    sorted(set(EXPECTED_SHA256SUMS_FILES) | {"SHA256SUMS"})
)

EXPECTED_REPO_DIRS: Tuple[str, ...] = (
    "certificates",
    "data",
    "figures",
    "paper",
    "verification",
    "witnesses",
)

CANONICAL_FIGURE_SPECS: Dict[str, Tuple[int, int]] = {
    "figures/fig1_harborth_families.png": (1200, 760),
    "figures/fig2_exponent4_landscape.png": (1200, 790),
}

RECORDS_CSV_HEADERS: Tuple[str, ...] = (
    "constant",
    "group",
    "rank",
    "order",
    "prior_lb",
    "prior_ub",
    "prior_source",
    "theorem3_ub",
    "certified_result",
    "classification",
    "witness_file",
    "certificate_branches",
)

DEAD_END_LEDGER_HEADERS: Tuple[str, ...] = (
    "constant",
    "group",
    "rank",
    "order",
    "prior_lower_bound",
    "prior_upper_bound",
    "prior_source",
    "method_attempted",
    "result_value",
    "status",
    "notes",
)

ZENODO_EXPECTED_VERSION = "v1.0.1"
ZENODO_EXPECTED_ORCID = "0009-0002-3379-4540"

# Compiled strict fullmatch regexes (\A...\Z only)
_INT_TOKEN_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)\Z")
_SHA256_LINE_RE = re.compile(r"\A([0-9a-f]{64})  ([^\x00\r\n]+)\Z")
_HEX_40_RE = re.compile(r"\A[0-9a-f]{40}\Z")
_HEX_64_RE = re.compile(r"\A[0-9a-f]{64}\Z")
_HEX_2_RE = re.compile(r"\A[0-9a-f]{2}\Z")
_HEX_38_RE = re.compile(r"\A[0-9a-f]{38}\Z")
_PACK_FILE_RE = re.compile(r"\Apack-[0-9a-f]{40}\.(?:pack|idx|rev|bitmap|mtimes)\Z")
_GRAPH_FILE_RE = re.compile(r"\Agraph-[0-9a-f]{40}\.graph\Z")
_PNG_CHUNK_TYPE_RE = re.compile(r"\A[A-Za-z]{4}\Z")
_SEMVER_TAG_RE = re.compile(r"\Av[0-9]+\.[0-9]+\.[0-9]+\Z")
_ORCID_RE = re.compile(r"\A[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]\Z")
_GIT_CORE_HEADER_RE = re.compile(r"\A\[core\]\Z")

# Character validation patterns (used strictly via search for forbidden chars)
_FORBIDDEN_TEXT_NO_TAB_RE = re.compile(r"[\x00-\x09\x0b-\x1f\x7f-\x9f\ud800-\udfff\u2028\u2029\ufeff]")
_FORBIDDEN_TEXT_ALLOW_TAB_RE = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f\ud800-\udfff\u2028\u2029\ufeff]")
_FORBIDDEN_JSON_STR_RE = re.compile(r"[\x00-\x1f\x7f-\x9f\ud800-\udfff\u2028\u2029\ufeff]")
_FORBIDDEN_PATH_CHAR_RE = re.compile(r"[\x00-\x1f\x7f-\x9f\ud800-\udfff\u2028\u2029\ufeff]")

# PNG constants
_PNG_SIG = b"\x89PNG\r\n\x1a\n"
_PNG_CRITICAL_KNOWN = frozenset((b"IHDR", b"PLTE", b"IDAT", b"IEND"))
_PNG_VALID_DEPTHS: Dict[int, Tuple[int, ...]] = {
    0: (1, 2, 4, 8, 16),
    2: (8, 16),
    3: (1, 2, 4, 8),
    4: (8, 16),
    6: (8, 16),
}
_PNG_SAMPLES_PER_PIXEL: Dict[int, int] = {
    0: 1,
    2: 3,
    3: 1,
    4: 2,
    6: 4,
}
_ADAM7_X0 = (0, 4, 0, 2, 0, 1, 0)
_ADAM7_XS = (8, 8, 4, 4, 2, 2, 1)
_ADAM7_Y0 = (0, 0, 4, 0, 2, 0, 1)
_ADAM7_YS = (8, 8, 8, 4, 4, 2, 2)

# Git allowlists (strict standard repository layout only)
_GIT_TOP_ALLOWED_FILES = frozenset(
    (
        "HEAD",
        "config",
        "description",
        "index",
        "packed-refs",
        "COMMIT_EDITMSG",
        "ORIG_HEAD",
        "FETCH_HEAD",
        "MERGE_HEAD",
        "MERGE_MSG",
        "MERGE_MODE",
        "CHERRY_PICK_HEAD",
        "REVERT_HEAD",
        "AUTO_MERGE",
        "shallow",
    )
)
_GIT_TOP_ALLOWED_DIRS = frozenset(
    (
        "hooks",
        "info",
        "logs",
        "objects",
        "refs",
        "rr-cache",
        "branches",
    )
)
_GIT_OBJECTS_INFO_ALLOWED_FILES = frozenset(
    (
        "packs",
        "alternates",
        "http-alternates",
        "commit-graph",
    )
)
_GIT_OBJECTS_INFO_ALLOWED_DIRS = frozenset(("commit-graphs",))
_GIT_REF_FORBIDDEN_CHARS = frozenset(" ~^:?*[\\")


# ---------------------------------------------------------------------------
# Always-on runtime guards (active under -O and -OO)
# ---------------------------------------------------------------------------


def require(cond: bool, msg: str) -> None:
    """Always-on invariant check raising ValueError even under -O/-OO."""
    if type(cond) is not bool:
        raise ValueError("require() condition must be a strict bool")
    if type(msg) is not str:
        raise ValueError("require() message must be a strict str")
    if not cond:
        raise ValueError(msg)


def python_subprocess_flags() -> List[str]:
    """Propagate -B, -O/-OO, and -S flags to child Python invocations."""
    flags = ["-B"]
    if sys.flags.optimize >= 2:
        flags.append("-OO")
    elif sys.flags.optimize == 1:
        flags.append("-O")
    if sys.flags.no_site:
        flags.append("-S")
    return flags


def require_strict_bool(val: Any, name: str = "value") -> bool:
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    if type(val) is not bool:
        raise ValueError(f"{name} must be a strict bool")
    return val


def require_strict_str(val: Any, name: str = "value", *, non_empty: bool = False) -> str:
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    if type(non_empty) is not bool:
        raise ValueError("non_empty must be a strict bool")
    if type(val) is not str:
        raise ValueError(f"{name} must be a strict str")
    if non_empty and len(val) == 0:
        raise ValueError(f"{name} must be non-empty")
    return val


def require_strict_bytes(val: Any, name: str = "value") -> bytes:
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    if type(val) is not bytes:
        raise ValueError(f"{name} must be strict bytes")
    return val


def require_strict_int(
    val: Any,
    name: str = "value",
    *,
    lo: Optional[int] = None,
    hi: Optional[int] = None,
    max_digits: Optional[int] = None,
) -> int:
    """Enforce exact Python int (rejecting bool and float) and optional bounds."""
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    if lo is not None and type(lo) is not int:
        raise ValueError("lo bound must be a strict int or None")
    if hi is not None and type(hi) is not int:
        raise ValueError("hi bound must be a strict int or None")
    if max_digits is not None:
        if type(max_digits) is not int or max_digits < 1:
            raise ValueError("max_digits must be a strict int >= 1 or None")
    if lo is not None and hi is not None and lo > hi:
        raise ValueError("Invalid bounds: lo > hi")
    if type(val) is not int:
        raise ValueError(f"{name} must be a strict int (bool/float rejected)")
    if max_digits is not None:
        abs_v = -val if val < 0 else val
        bl = abs_v.bit_length()
        if bl > max_digits * 4:
            raise ValueError(f"{name} exceeds maximum digit limit ({max_digits})")
        if bl >= (max_digits * 33219) // 10000:
            if abs_v >= 10**max_digits:
                raise ValueError(f"{name} exceeds maximum digit limit ({max_digits})")
    if lo is not None and val < lo:
        raise ValueError(f"{name} is below lower bound {lo}")
    if hi is not None and val > hi:
        raise ValueError(f"{name} exceeds upper bound {hi}")
    return val


def require_strict_finite_real(val: Any, name: str = "value") -> float:
    """Enforce strict Python int or finite float (rejecting bool, np.bool_, NaN, Inf)."""
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    t = type(val)
    if t is int:
        if val.bit_length() > 1020:
            raise ValueError(f"{name} integer magnitude overflows IEEE-754 float")
        return float(val)
    if t is float:
        if not math.isfinite(val):
            raise ValueError(f"{name} must be finite")
        return val
    raise ValueError(f"{name} must be a strict int or finite float (bool/numpy bool rejected)")


def require_strict_real_sequence(seq: Any, name: str = "sequence") -> Tuple[float, ...]:
    """Validate a sequence of strict int/finite float values, rejecting bool/np.bool_."""
    if type(name) is not str:
        raise ValueError("Parameter name must be a strict str")
    if type(seq) not in (list, tuple):
        raise ValueError(f"{name} must be a list or tuple")
    out: List[float] = []
    for idx, elem in enumerate(seq):
        out.append(require_strict_finite_real(elem, f"{name}[{idx}]"))
    return tuple(out)


# ---------------------------------------------------------------------------
# Strict raw-byte UTF-8 LF-only decoding (explicit LF splitting only)
# ---------------------------------------------------------------------------


def validate_strict_text(
    text: str,
    *,
    require_trailing_lf: bool = False,
    allow_tabs: bool = False,
    source_name: str = "<text>",
) -> str:
    require_strict_str(text, "text")
    require_strict_bool(require_trailing_lf, "require_trailing_lf")
    require_strict_bool(allow_tabs, "allow_tabs")
    require_strict_str(source_name, "source_name")
    pat = _FORBIDDEN_TEXT_ALLOW_TAB_RE if allow_tabs else _FORBIDDEN_TEXT_NO_TAB_RE
    m = pat.search(text)
    if m is not None:
        cp = ord(m.group(0))
        raise ValueError(f"{source_name}: forbidden control/line-break character U+{cp:04X}")
    if require_trailing_lf and len(text) > 0 and not text.endswith("\n"):
        raise ValueError(f"{source_name}: missing required trailing LF")
    return text


def decode_strict_utf8_lf(
    raw: bytes,
    *,
    require_trailing_lf: bool = False,
    allow_tabs: bool = False,
    source_name: str = "<bytes>",
) -> str:
    require_strict_bytes(raw, "raw")
    require_strict_bool(require_trailing_lf, "require_trailing_lf")
    require_strict_bool(allow_tabs, "allow_tabs")
    require_strict_str(source_name, "source_name")
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"{source_name}: UTF-8 BOM rejected")
    if b"\x00" in raw:
        raise ValueError(f"{source_name}: NUL byte rejected")
    if b"\r" in raw:
        raise ValueError(f"{source_name}: CR byte rejected (LF-only required)")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{source_name}: invalid UTF-8 ({exc})") from exc
    return validate_strict_text(
        text,
        require_trailing_lf=require_trailing_lf,
        allow_tabs=allow_tabs,
        source_name=source_name,
    )


def split_lf_lines(text: str, *, keep_empty_final: bool = False) -> List[str]:
    """Split strict LF-only text into lines explicitly on LF."""
    require_strict_str(text, "text")
    require_strict_bool(keep_empty_final, "keep_empty_final")
    if "\r" in text:
        raise ValueError("CR character rejected in LF-only text")
    if text == "":
        return []
    if text.endswith("\n") and not keep_empty_final:
        body = text[:-1]
        if body == "":
            return [""]
        return body.split("\n")
    return text.split("\n")


# ---------------------------------------------------------------------------
# Raw-component POSIX path resolver & non-blocking regular-file I/O
# ---------------------------------------------------------------------------


def _is_macos_os_symlink_root(cur: str, comp: str, next_path: str) -> Optional[str]:
    """Allow only leading macOS /tmp, /var, /etc -> /private/{tmp,var,etc} symlinks."""
    if sys.platform != "darwin":
        return None
    if cur != "/" or comp not in ("tmp", "var", "etc"):
        return None
    try:
        st = os.lstat(next_path)
    except OSError:
        return None
    if not stat.S_ISLNK(st.st_mode):
        return None
    try:
        target = os.readlink(next_path)
    except OSError:
        return None
    if target not in (f"private/{comp}", f"/private/{comp}"):
        return None
    priv_path = f"/private/{comp}"
    try:
        pst = os.lstat(priv_path)
    except OSError:
        return None
    if stat.S_ISLNK(pst.st_mode) or not stat.S_ISDIR(pst.st_mode):
        return None
    return priv_path


def _check_raw_path_str(raw_path: str, name: str = "path") -> str:
    require_strict_str(raw_path, name, non_empty=True)
    if _FORBIDDEN_PATH_CHAR_RE.search(raw_path) is not None:
        raise ValueError(f"{name}: forbidden control/NUL character in path")
    return raw_path


def _walk_existing_dir_path(raw_path: str, *, allow_root_os_symlinks: bool = True) -> str:
    """Resolve an existing directory walking raw components without collapsing symlinks/files."""
    _check_raw_path_str(raw_path, "dir_path")
    require_strict_bool(allow_root_os_symlinks, "allow_root_os_symlinks")
    if raw_path == "/":
        st = os.lstat("/")
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError("Root '/' is not a directory")
        return "/"
    if raw_path.startswith("/"):
        cur = "/"
        parts = raw_path[1:].split("/")
    else:
        cur = _walk_existing_dir_path(os.getcwd(), allow_root_os_symlinks=allow_root_os_symlinks)
        parts = raw_path.split("/")

    # Strip a single trailing empty segment from trailing '/' on directories,
    # while still validating that the path resolves to a real directory.
    if parts and parts[-1] == "":
        parts = parts[:-1]

    last_was_os_symlink = False
    for idx, comp in enumerate(parts):
        if comp == "":
            raise ValueError(f"Empty path segment in directory path: {raw_path!r}")
        if comp == ".":
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '.': {cur!r}")
            last_was_os_symlink = False
            continue
        if comp == "..":
            if last_was_os_symlink:
                raise ValueError(f"Parent traversal '..' after symlink rejected: {raw_path!r}")
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '..': {cur!r}")
            cur = os.path.dirname(cur) or "/"
            last_was_os_symlink = False
            continue

        nxt = "/" + comp if cur == "/" else cur + "/" + comp
        if allow_root_os_symlinks and cur == "/" and idx == 0:
            priv = _is_macos_os_symlink_root(cur, comp, nxt)
            if priv is not None:
                cur = priv
                last_was_os_symlink = True
                continue
        try:
            st = os.lstat(nxt)
        except OSError as exc:
            raise ValueError(f"Path component does not exist or is unreadable: {nxt!r}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink component rejected: {nxt!r}")
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Expected directory component, found non-directory: {nxt!r}")
        cur = nxt
        last_was_os_symlink = False

    st_final = os.lstat(cur)
    if stat.S_ISLNK(st_final.st_mode) or not stat.S_ISDIR(st_final.st_mode):
        raise ValueError(f"Resolved path is not a real directory: {cur!r}")
    return cur


def resolve_regular_file_path(raw_path: str, *, allow_root_os_symlinks: bool = True) -> str:
    """
    Strictly walk raw POSIX path components for an existing regular file.
    Rejects trailing '/', '/.', 'file/..', 'sym/..', symlinks (except leading
    macOS /tmp, /var, /etc OS symlinks), and non-regular files (FIFOs, dirs, etc.).
    """
    _check_raw_path_str(raw_path, "file_path")
    require_strict_bool(allow_root_os_symlinks, "allow_root_os_symlinks")
    if raw_path.endswith("/"):
        raise ValueError(f"Trailing slash rejected on regular file path: {raw_path!r}")
    if raw_path.startswith("/"):
        cur = "/"
        parts = raw_path[1:].split("/")
    else:
        cur = _walk_existing_dir_path(os.getcwd(), allow_root_os_symlinks=allow_root_os_symlinks)
        parts = raw_path.split("/")

    if not parts or parts[-1] in ("", ".", ".."):
        raise ValueError(f"Invalid terminal path component for regular file: {raw_path!r}")

    last_was_os_symlink = False
    for idx, comp in enumerate(parts):
        is_last = idx == len(parts) - 1
        if comp == "":
            raise ValueError(f"Empty path segment rejected in file path: {raw_path!r}")
        if comp == ".":
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '.': {cur!r}")
            last_was_os_symlink = False
            continue
        if comp == "..":
            if last_was_os_symlink:
                raise ValueError(f"Parent traversal '..' after symlink rejected: {raw_path!r}")
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '..': {cur!r}")
            cur = os.path.dirname(cur) or "/"
            last_was_os_symlink = False
            continue

        nxt = "/" + comp if cur == "/" else cur + "/" + comp
        if not is_last and allow_root_os_symlinks and cur == "/" and idx == 0:
            priv = _is_macos_os_symlink_root(cur, comp, nxt)
            if priv is not None:
                cur = priv
                last_was_os_symlink = True
                continue
        try:
            st = os.lstat(nxt)
        except OSError as exc:
            raise ValueError(f"Path component missing or unreadable: {nxt!r}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink rejected: {nxt!r}")
        if is_last:
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Expected regular file, found non-regular entry: {nxt!r}")
            cur = nxt
        else:
            if not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory intermediate component rejected: {nxt!r}")
            cur = nxt
            last_was_os_symlink = False

    return cur


def resolve_existing_dir_path(raw_path: str, *, allow_root_os_symlinks: bool = True) -> str:
    """Public strict raw-component resolver for an existing directory."""
    return _walk_existing_dir_path(raw_path, allow_root_os_symlinks=allow_root_os_symlinks)


def resolve_output_target_path(
    raw_path: str,
    *,
    allow_root_os_symlinks: bool = True,
) -> Tuple[str, str]:
    """
    Strictly walk raw POSIX path components for an output file target.
    Returns (resolved_parent_dir, basename).
    Rejects trailing '/', '/.', '/..', 'file/..', 'sym/..', symlinks, and
    non-directory intermediate components. Parent directory must exist.
    """
    _check_raw_path_str(raw_path, "output_path")
    require_strict_bool(allow_root_os_symlinks, "allow_root_os_symlinks")
    if raw_path.endswith("/"):
        raise ValueError(f"Trailing slash rejected on output file path: {raw_path!r}")
    if raw_path.startswith("/"):
        cur = "/"
        parts = raw_path[1:].split("/")
    else:
        cur = _walk_existing_dir_path(os.getcwd(), allow_root_os_symlinks=allow_root_os_symlinks)
        parts = raw_path.split("/")

    if not parts or parts[-1] in ("", ".", ".."):
        raise ValueError(f"Invalid terminal filename in output path: {raw_path!r}")

    last_was_os_symlink = False
    for idx, comp in enumerate(parts[:-1]):
        if comp == "":
            raise ValueError(f"Empty path segment rejected in output path: {raw_path!r}")
        if comp == ".":
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '.': {cur!r}")
            last_was_os_symlink = False
            continue
        if comp == "..":
            if last_was_os_symlink:
                raise ValueError(f"Parent traversal '..' after symlink rejected: {raw_path!r}")
            st = os.lstat(cur)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory traversed via '..': {cur!r}")
            cur = os.path.dirname(cur) or "/"
            last_was_os_symlink = False
            continue

        nxt = "/" + comp if cur == "/" else cur + "/" + comp
        if allow_root_os_symlinks and cur == "/" and idx == 0:
            priv = _is_macos_os_symlink_root(cur, comp, nxt)
            if priv is not None:
                cur = priv
                last_was_os_symlink = True
                continue
        try:
            st = os.lstat(nxt)
        except OSError as exc:
            raise ValueError(f"Output parent directory missing or unreadable: {nxt!r}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink ancestor rejected: {nxt!r}")
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Non-directory ancestor rejected: {nxt!r}")
        cur = nxt
        last_was_os_symlink = False

    basename = parts[-1]
    if "/" in basename or basename in ("", ".", ".."):
        raise ValueError(f"Invalid output filename: {basename!r}")
    return cur, basename


def is_git_component_name(name: str) -> bool:
    """Return True if a path component matches .git under case/Unicode folding."""
    require_strict_str(name, "name")
    if name.casefold() == ".git":
        return True
    if unicodedata.normalize("NFC", name).casefold() == ".git":
        return True
    if unicodedata.normalize("NFD", name).casefold() == ".git":
        return True
    return False


def assert_no_git_component(raw_path: str, resolved_path: str) -> None:
    """Reject any .git / .GIT component in ancestor OR tail of raw or resolved paths."""
    require_strict_str(raw_path, "raw_path")
    require_strict_str(resolved_path, "resolved_path")
    for p in (raw_path, resolved_path):
        for comp in p.split("/"):
            if comp and is_git_component_name(comp):
                raise ValueError(f"Target path touches forbidden .git component: {p!r}")


def open_bound_dir_fd(dir_path: str) -> Tuple[int, Tuple[int, int]]:
    """
    Walk from '/' opening every directory step with O_RDONLY | O_DIRECTORY | O_NOFOLLOW
    so the returned (dir_fd, (st_dev, st_ino)) is bound without symlink races.
    """
    resolved = resolve_existing_dir_path(dir_path)
    o_flags = os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open("/", o_flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError("Root '/' is not a directory")
        if resolved != "/":
            parts = resolved[1:].split("/")
            for comp in parts:
                next_fd = os.open(comp, o_flags, dir_fd=fd)
                os.close(fd)
                fd = next_fd
                st = os.fstat(fd)
                if not stat.S_ISDIR(st.st_mode):
                    raise ValueError(f"Bound ancestor is not a directory: {comp!r}")
        return fd, (st.st_dev, st.st_ino)
    except Exception:
        os.close(fd)
        raise


def read_regular_file_bytes(
    path_str: str,
    *,
    allow_root_os_symlinks: bool = True,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    max_bytes: Optional[int] = None,
) -> bytes:
    """
    Non-blocking regular-file reader with lstat pre-check, O_NOFOLLOW | O_NONBLOCK,
    fstat S_ISREG + (st_dev, st_ino) identity verification, and single-read bytes_cache.
    """
    if bytes_cache is not None and type(bytes_cache) is not dict:
        raise ValueError("bytes_cache must be a dict or None")
    if max_bytes is not None:
        require_strict_int(max_bytes, "max_bytes", lo=0)

    resolved = resolve_regular_file_path(path_str, allow_root_os_symlinks=allow_root_os_symlinks)
    if bytes_cache is not None and resolved in bytes_cache:
        cached = bytes_cache[resolved]
        require_strict_bytes(cached, "cached_bytes")
        if max_bytes is not None and len(cached) > max_bytes:
            raise ValueError(f"File {resolved!r} exceeds max_bytes={max_bytes}")
        return cached

    try:
        st_lstat = os.lstat(resolved)
    except OSError as exc:
        raise ValueError(f"Cannot lstat file {resolved!r}: {exc}") from exc
    if stat.S_ISLNK(st_lstat.st_mode) or not stat.S_ISREG(st_lstat.st_mode):
        raise ValueError(f"Refusing non-regular file (symlink/FIFO/dir/device): {resolved!r}")

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(resolved, flags)
    except OSError as exc:
        raise ValueError(f"Cannot open regular file {resolved!r}: {exc}") from exc

    try:
        st_fstat = os.fstat(fd)
        if not stat.S_ISREG(st_fstat.st_mode):
            raise ValueError(f"Opened descriptor is not a regular file: {resolved!r}")
        if (st_fstat.st_dev, st_fstat.st_ino) != (st_lstat.st_dev, st_lstat.st_ino):
            raise ValueError(f"File identity changed between lstat and open: {resolved!r}")
        if max_bytes is not None and st_fstat.st_size > max_bytes:
            raise ValueError(f"File {resolved!r} exceeds max_bytes={max_bytes}")

        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 131072)
            if not chunk:
                break
            total += len(chunk)
            if max_bytes is not None and total > max_bytes:
                raise ValueError(f"File {resolved!r} exceeded max_bytes={max_bytes} during read")
            chunks.append(chunk)
        data = b"".join(chunks)
    finally:
        os.close(fd)

    if bytes_cache is not None:
        bytes_cache[resolved] = data
    return data


def sha256_hex(data: bytes) -> str:
    require_strict_bytes(data, "data")
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Strict hooked JSON parser & closed-schema .zenodo.json validator
# ---------------------------------------------------------------------------


def _validate_json_string(val: str, name: str = "json_string") -> str:
    require_strict_str(val, name)
    m = _FORBIDDEN_JSON_STR_RE.search(val)
    if m is not None:
        cp = ord(m.group(0))
        raise ValueError(f"{name}: forbidden control/surrogate/line-break char U+{cp:04X}")
    return val


def _validate_json_tree(obj: Any, *, max_depth: int = 32, _depth: int = 0) -> Any:
    require_strict_int(max_depth, "max_depth", lo=1, hi=256)
    require_strict_int(_depth, "_depth", lo=0)
    if _depth > max_depth:
        raise ValueError(f"JSON nesting depth exceeds maximum ({max_depth})")
    t = type(obj)
    if obj is None or t is bool:
        return obj
    if t is int:
        return obj
    if t is float:
        if not math.isfinite(obj):
            raise ValueError("Non-finite float rejected in JSON tree")
        if obj == 0.0 and math.copysign(1.0, obj) < 0.0:
            raise ValueError("Negative zero float (-0.0) rejected in JSON tree")
        return obj
    if t is str:
        return _validate_json_string(obj)
    if t is list:
        for item in obj:
            _validate_json_tree(item, max_depth=max_depth, _depth=_depth + 1)
        return obj
    if t is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise ValueError("JSON object keys must be strict str")
            _validate_json_string(k, "json_key")
            _validate_json_tree(v, max_depth=max_depth, _depth=_depth + 1)
        return obj
    raise ValueError(f"Unsupported type in JSON tree: {t.__name__}")


def _strict_json_parse_constant(token: str) -> Any:
    raise ValueError(f"Invalid JSON constant rejected: {token!r}")


def _strict_json_parse_int(token: str) -> int:
    require_strict_str(token, "int_token")
    if token == "-0":
        raise ValueError("Negative zero integer (-0) rejected in JSON")
    if _INT_TOKEN_RE.fullmatch(token) is None:
        raise ValueError(f"Invalid integer token in JSON: {token!r}")
    if len(token) > 1000:
        raise ValueError("JSON integer token exceeds digit limit")
    return int(token)


def _strict_json_parse_float(token: str) -> float:
    require_strict_str(token, "float_token")
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"JSON float overflow/non-finite value rejected: {token!r}")
    if val == 0.0:
        if token.startswith("-") or math.copysign(1.0, val) < 0.0:
            raise ValueError(f"JSON negative zero float rejected: {token!r}")
        mantissa = token.split("e", 1)[0].split("E", 1)[0]
        if any(ch in "123456789" for ch in mantissa):
            raise ValueError(f"JSON float underflow to zero rejected: {token!r}")
    return val


def _strict_json_object_pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        _validate_json_string(k, "json_key")
        if k in out:
            raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
        out[k] = v
    return out


def parse_strict_json(
    raw_or_text: Any,
    *,
    max_depth: int = 32,
    source_name: str = "<json>",
) -> Any:
    """Single hooked strict JSON parser rejecting NaN/Inf, -0/-0.0, overflow/underflow, dup keys, control chars."""
    require_strict_int(max_depth, "max_depth", lo=1, hi=256)
    require_strict_str(source_name, "source_name")
    if type(raw_or_text) is bytes:
        text = decode_strict_utf8_lf(raw_or_text, require_trailing_lf=False, source_name=source_name)
    elif type(raw_or_text) is str:
        text = validate_strict_text(raw_or_text, require_trailing_lf=False, source_name=source_name)
    else:
        raise ValueError("parse_strict_json expects bytes or str")

    try:
        parsed = json.loads(
            text,
            parse_float=_strict_json_parse_float,
            parse_int=_strict_json_parse_int,
            parse_constant=_strict_json_parse_constant,
            object_pairs_hook=_strict_json_object_pairs_hook,
        )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{source_name}: JSON parse error: {exc}") from exc

    return _validate_json_tree(parsed, max_depth=max_depth)


def dumps_strict_json(obj: Any, *, indent: Optional[int] = 2) -> str:
    if indent is not None:
        require_strict_int(indent, "indent", lo=0, hi=16)
    _validate_json_tree(obj)
    return json.dumps(obj, indent=indent, allow_nan=False)


def validate_orcid(orcid: str) -> str:
    """Validate strict ASCII ORCID format and ISO 7064 MOD 11-2 checksum."""
    require_strict_str(orcid, "orcid")
    if _ORCID_RE.fullmatch(orcid) is None:
        raise ValueError(f"Invalid ASCII ORCID format: {orcid!r}")
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:15]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected_check = "X" if result == 10 else str(result)
    if digits[15] != expected_check:
        raise ValueError(f"Invalid ORCID ISO 7064 MOD 11-2 checksum: {orcid!r}")
    return orcid


def validate_zenodo_json(
    obj: Any,
    *,
    expected_version: str = ZENODO_EXPECTED_VERSION,
    expected_orcid: str = ZENODO_EXPECTED_ORCID,
) -> Dict[str, Any]:
    """Closed-schema validation of .zenodo.json including ASCII ORCID ISO 7064 MOD 11-2."""
    require_strict_str(expected_version, "expected_version", non_empty=True)
    require_strict_str(expected_orcid, "expected_orcid", non_empty=True)
    validate_orcid(expected_orcid)
    _validate_json_tree(obj)
    if type(obj) is not dict:
        raise ValueError(".zenodo.json root must be a JSON object")

    expected_keys = frozenset(
        ("title", "upload_type", "description", "creators", "license", "version", "keywords")
    )
    actual_keys = frozenset(obj.keys())
    if actual_keys != expected_keys:
        missing = sorted(expected_keys - actual_keys)
        extra = sorted(actual_keys - expected_keys)
        raise ValueError(f".zenodo.json schema mismatch (missing={missing}, extra={extra})")

    title = require_strict_str(obj["title"], ".zenodo.json title", non_empty=True)
    description = require_strict_str(obj["description"], ".zenodo.json description", non_empty=True)
    for field_name, field_val in (("title", title), ("description", description)):
        if "\u2014" in field_val or "\u2013" in field_val:
            raise ValueError(f".zenodo.json {field_name} contains forbidden em/en dash")

    upload_type = require_strict_str(obj["upload_type"], ".zenodo.json upload_type")
    if upload_type != "dataset":
        raise ValueError(f".zenodo.json upload_type must be 'dataset', got {upload_type!r}")

    license_val = require_strict_str(obj["license"], ".zenodo.json license")
    if license_val != "MIT":
        raise ValueError(f".zenodo.json license must be 'MIT', got {license_val!r}")

    version = require_strict_str(obj["version"], ".zenodo.json version")
    if _SEMVER_TAG_RE.fullmatch(version) is None:
        raise ValueError(f".zenodo.json version must match vX.Y.Z, got {version!r}")
    if version != expected_version:
        raise ValueError(f".zenodo.json version must be {expected_version!r}, got {version!r}")

    creators = obj["creators"]
    if type(creators) is not list or len(creators) == 0:
        raise ValueError(".zenodo.json creators must be a non-empty list")
    creator_keys = frozenset(("name", "affiliation", "orcid"))
    found_expected_orcid = False
    for idx, creator in enumerate(creators):
        if type(creator) is not dict:
            raise ValueError(f".zenodo.json creators[{idx}] must be an object")
        if frozenset(creator.keys()) != creator_keys:
            raise ValueError(f".zenodo.json creators[{idx}] has unexpected keys: {sorted(creator.keys())}")
        cname = require_strict_str(creator["name"], f"creators[{idx}].name", non_empty=True)
        caff = require_strict_str(creator["affiliation"], f"creators[{idx}].affiliation", non_empty=True)
        corcid = validate_orcid(creator["orcid"])
        if "\u2014" in cname or "\u2013" in cname or "\u2014" in caff or "\u2013" in caff:
            raise ValueError(f".zenodo.json creators[{idx}] contains forbidden em/en dash")
        if corcid == expected_orcid:
            found_expected_orcid = True
    if not found_expected_orcid:
        raise ValueError(f".zenodo.json creators missing expected ORCID {expected_orcid}")

    keywords = obj["keywords"]
    if type(keywords) is not list or len(keywords) == 0:
        raise ValueError(".zenodo.json keywords must be a non-empty list")
    seen_kw: Set[str] = set()
    for idx, kw in enumerate(keywords):
        kw_s = require_strict_str(kw, f"keywords[{idx}]", non_empty=True)
        if "\u2014" in kw_s or "\u2013" in kw_s:
            raise ValueError(f".zenodo.json keywords[{idx}] contains forbidden em/en dash")
        if kw_s in seen_kw:
            raise ValueError(f".zenodo.json duplicate keyword: {kw_s!r}")
        seen_kw.add(kw_s)

    return obj


# ---------------------------------------------------------------------------
# Strict RFC 4180 CSV parser (single-line cells, zero bare quotes, exact headers)
# ---------------------------------------------------------------------------


def _parse_rfc4180_line(line: str, line_no: int) -> List[str]:
    require_strict_str(line, "csv_line")
    require_strict_int(line_no, "line_no", lo=1)
    fields: List[str] = []
    n = len(line)
    i = 0
    while True:
        if i < n and line[i] == '"':
            i += 1
            buf: List[str] = []
            closed = False
            while i < n:
                ch = line[i]
                if ch == '"':
                    if i + 1 < n and line[i + 1] == '"':
                        buf.append('"')
                        i += 2
                    else:
                        i += 1
                        closed = True
                        break
                else:
                    buf.append(ch)
                    i += 1
            if not closed:
                raise ValueError(f"CSV line {line_no}: unclosed quoted field (or multiline cell)")
            fields.append("".join(buf))
            if i == n:
                break
            if line[i] != ",":
                raise ValueError(f"CSV line {line_no}: trailing character after closing quote")
            i += 1
            if i == n:
                fields.append("")
                break
        else:
            start = i
            while i < n and line[i] != ",":
                if line[i] == '"':
                    raise ValueError(f"CSV line {line_no}: bare quote in unquoted field")
                i += 1
            fields.append(line[start:i])
            if i == n:
                break
            i += 1
            if i == n:
                fields.append("")
                break
    return fields


def parse_strict_csv(
    raw_or_text: Any,
    expected_headers: Tuple[str, ...],
    *,
    source_name: str = "<csv>",
) -> List[Dict[str, str]]:
    """
    Parse CSV strictly per RFC 4180 rejecting bare quotes in unquoted fields,
    unclosed quotes, trailing chars after closing quote, multiline cells,
    and header mismatches, cross-checked against csv.reader(..., strict=True).
    """
    require_strict_str(source_name, "source_name")
    if type(expected_headers) is not tuple or len(expected_headers) == 0:
        raise ValueError("expected_headers must be a non-empty tuple of str")
    for idx, h in enumerate(expected_headers):
        require_strict_str(h, f"expected_headers[{idx}]", non_empty=True)

    if type(raw_or_text) is bytes:
        text = decode_strict_utf8_lf(raw_or_text, require_trailing_lf=True, source_name=source_name)
    elif type(raw_or_text) is str:
        text = validate_strict_text(raw_or_text, require_trailing_lf=False, source_name=source_name)
    else:
        raise ValueError("parse_strict_csv expects bytes or str")

    lines = split_lf_lines(text)
    if not lines:
        raise ValueError(f"{source_name}: empty CSV file")

    parsed_rows: List[List[str]] = []
    ncols = len(expected_headers)
    for line_no, line in enumerate(lines, 1):
        if line == "":
            raise ValueError(f"{source_name}: blank line at line {line_no}")
        row = _parse_rfc4180_line(line, line_no)
        if len(row) != ncols:
            raise ValueError(
                f"{source_name}: line {line_no} column count {len(row)} != expected {ncols}"
            )
        parsed_rows.append(row)

    # Cross-check with Python stdlib strict csv.reader
    try:
        stdlib_rows = list(csv.reader(io.StringIO(text, newline=""), strict=True))
    except csv.Error as exc:
        raise ValueError(f"{source_name}: csv.reader(strict=True) rejected CSV: {exc}") from exc

    if stdlib_rows != parsed_rows:
        raise ValueError(f"{source_name}: strict RFC 4180 parser disagreed with csv.reader(strict=True)")

    for row_idx, row in enumerate(stdlib_rows, 1):
        for cell in row:
            if "\n" in cell or "\r" in cell:
                raise ValueError(f"{source_name}: multiline cell rejected at row {row_idx}")

    if tuple(parsed_rows[0]) != expected_headers:
        raise ValueError(
            f"{source_name}: header mismatch: got {tuple(parsed_rows[0])!r}, expected {expected_headers!r}"
        )

    return [dict(zip(expected_headers, row)) for row in parsed_rows[1:]]


# ---------------------------------------------------------------------------
# Full PNG structural, CRC, tRNS, zlib, scanline, palette, and Pillow validator
# ---------------------------------------------------------------------------


def _paeth_predictor(a: int, b: int, c: int) -> int:
    require_strict_int(a, "a", lo=0, hi=255)
    require_strict_int(b, "b", lo=0, hi=255)
    require_strict_int(c, "c", lo=0, hi=255)
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _adam7_pass_dims(width: int, height: int, pass_idx: int) -> Tuple[int, int]:
    require_strict_int(width, "width", lo=1, hi=0x7FFFFFFF)
    require_strict_int(height, "height", lo=1, hi=0x7FFFFFFF)
    require_strict_int(pass_idx, "pass_idx", lo=0, hi=6)
    x0 = _ADAM7_X0[pass_idx]
    xs = _ADAM7_XS[pass_idx]
    y0 = _ADAM7_Y0[pass_idx]
    ys = _ADAM7_YS[pass_idx]
    pw = 0 if width <= x0 else (width - x0 + xs - 1) // xs
    ph = 0 if height <= y0 else (height - y0 + ys - 1) // ys
    return pw, ph


def _unfilter_scanlines(
    raw_data: Any,
    width: int,
    height: int,
    bpp: int,
    stride: Optional[int] = None,
) -> List[bytes]:
    if type(raw_data) not in (bytes, bytearray):
        raise ValueError("raw_data must be bytes or bytearray")
    require_strict_int(width, "width", lo=1, hi=0x7FFFFFFF)
    require_strict_int(height, "height", lo=1, hi=0x7FFFFFFF)
    require_strict_int(bpp, "bpp", lo=1, hi=16)
    if stride is None:
        row_bytes = width * bpp
    else:
        row_bytes = require_strict_int(stride, "stride", lo=1, hi=0x7FFFFFFF)

    expected_len = height * (1 + row_bytes)
    if len(raw_data) != expected_len:
        raise ValueError(
            f"PNG scanline byte length mismatch: got {len(raw_data)}, expected {expected_len}"
        )

    rows: List[bytes] = []
    prev = bytearray(row_bytes)
    pos = 0
    for y in range(height):
        ftype = raw_data[pos]
        pos += 1
        row = bytearray(raw_data[pos : pos + row_bytes])
        pos += row_bytes
        if ftype == 0:
            pass
        elif ftype == 1:
            for i in range(bpp, row_bytes):
                row[i] = (row[i] + row[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(row_bytes):
                row[i] = (row[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(row_bytes):
                left = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((left + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(row_bytes):
                left = row[i - bpp] if i >= bpp else 0
                up = prev[i]
                up_left = prev[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + _paeth_predictor(left, up, up_left)) & 0xFF
        else:
            raise ValueError(f"Invalid PNG filter type {ftype} at scanline {y}")
        prev = row
        rows.append(bytes(row))
    return rows


def _check_palette_bounds(
    rows: Any,
    width: int,
    bit_depth: int,
    palette_entries: int,
) -> None:
    require_strict_int(width, "width", lo=1, hi=0x7FFFFFFF)
    require_strict_int(bit_depth, "bit_depth", lo=1, hi=8)
    if bit_depth not in (1, 2, 4, 8):
        raise ValueError(f"Invalid indexed PNG bit depth: {bit_depth}")
    require_strict_int(palette_entries, "palette_entries", lo=1, hi=256)
    if type(rows) not in (list, tuple):
        raise ValueError("rows must be a list or tuple of bytes/bytearray")

    expected_row_bytes = (width * bit_depth + 7) // 8
    mask = (1 << bit_depth) - 1
    pixels_per_byte = 8 // bit_depth

    for y, row in enumerate(rows):
        if type(row) not in (bytes, bytearray):
            raise ValueError(f"Palette check row {y} must be bytes or bytearray")
        if len(row) != expected_row_bytes:
            raise ValueError(
                f"Palette check row {y} length {len(row)} != expected {expected_row_bytes}"
            )
        if bit_depth == 8:
            for x in range(width):
                if row[x] >= palette_entries:
                    raise ValueError(
                        f"Palette index {row[x]} out of bounds (>= {palette_entries}) at ({x}, {y})"
                    )
        else:
            px = 0
            for byte_val in row:
                for slot in range(pixels_per_byte):
                    if px >= width:
                        break
                    shift = 8 - bit_depth * (slot + 1)
                    pidx = (byte_val >> shift) & mask
                    if pidx >= palette_entries:
                        raise ValueError(
                            f"Palette index {pidx} out of bounds (>= {palette_entries}) at ({px}, {y})"
                        )
                    px += 1


def _png_chunk(chunk_type: bytes, data: bytes) -> bytes:
    require_strict_bytes(chunk_type, "chunk_type")
    require_strict_bytes(data, "data")
    if len(chunk_type) != 4 or _PNG_CHUNK_TYPE_RE.fullmatch(chunk_type.decode("latin1")) is None:
        raise ValueError("PNG chunk_type must be 4 ASCII letters")
    if len(data) > 0x7FFFFFFF:
        raise ValueError("PNG chunk data exceeds 2^31 - 1 bytes")
    crc = zlib.crc32(chunk_type + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + chunk_type + data + struct.pack(">I", crc)


def build_minimal_png(
    width: int,
    height: int,
    *,
    bit_depth: int = 8,
    color_type: int = 2,
    interlace: int = 0,
    plte: Optional[bytes] = None,
    trns: Optional[bytes] = None,
    extra_chunks_before_idat: Sequence[Tuple[bytes, bytes]] = (),
    raw_scanlines: Optional[bytes] = None,
) -> bytes:
    """Build a valid PNG byte stream (useful for deterministic selftests and figure output)."""
    require_strict_int(width, "width", lo=1, hi=16384)
    require_strict_int(height, "height", lo=1, hi=16384)
    require_strict_int(bit_depth, "bit_depth", lo=1, hi=16)
    require_strict_int(color_type, "color_type", lo=0, hi=6)
    require_strict_int(interlace, "interlace", lo=0, hi=1)
    if color_type not in _PNG_VALID_DEPTHS or bit_depth not in _PNG_VALID_DEPTHS[color_type]:
        raise ValueError(f"Unsupported PNG color_type={color_type}, bit_depth={bit_depth}")
    if plte is not None:
        require_strict_bytes(plte, "plte")
    if trns is not None:
        require_strict_bytes(trns, "trns")
    if raw_scanlines is not None:
        require_strict_bytes(raw_scanlines, "raw_scanlines")
    if type(extra_chunks_before_idat) not in (list, tuple):
        raise ValueError("extra_chunks_before_idat must be a list or tuple")

    spp = _PNG_SAMPLES_PER_PIXEL[color_type]
    if raw_scanlines is None:
        if interlace == 0:
            stride = (width * spp * bit_depth + 7) // 8
            raw_scanlines = (b"\x00" + bytes(stride)) * height
        else:
            parts: List[bytes] = []
            for p_idx in range(7):
                pw, ph = _adam7_pass_dims(width, height, p_idx)
                if pw > 0 and ph > 0:
                    stride = (pw * spp * bit_depth + 7) // 8
                    parts.append((b"\x00" + bytes(stride)) * ph)
            raw_scanlines = b"".join(parts)

    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, interlace)
    out = bytearray(_PNG_SIG)
    out.extend(_png_chunk(b"IHDR", ihdr))
    for ctype, cdata in extra_chunks_before_idat:
        out.extend(_png_chunk(ctype, cdata))
    if plte is not None:
        out.extend(_png_chunk(b"PLTE", plte))
    if trns is not None:
        out.extend(_png_chunk(b"tRNS", trns))
    out.extend(_png_chunk(b"IDAT", zlib.compress(raw_scanlines, level=9)))
    out.extend(_png_chunk(b"IEND", b""))
    return bytes(out)


def validate_png_bytes(
    raw: bytes,
    *,
    expected_size: Optional[Tuple[int, int]] = None,
    max_bytes: Optional[int] = None,
) -> Dict[str, Any]:
    """
    Full PNG structural + CRC + unknown-critical-chunk + color-specific tRNS +
    zlib + scanline + palette-bounds + Pillow verify()/load() validator.
    """
    require_strict_bytes(raw, "raw")
    exp_w: Optional[int] = None
    exp_h: Optional[int] = None
    if expected_size is not None:
        if type(expected_size) is not tuple or len(expected_size) != 2:
            raise ValueError("expected_size must be a 2-tuple of strict ints or None")
        exp_w = require_strict_int(expected_size[0], "expected_size[0]", lo=1, hi=0x7FFFFFFF)
        exp_h = require_strict_int(expected_size[1], "expected_size[1]", lo=1, hi=0x7FFFFFFF)
    if max_bytes is not None:
        require_strict_int(max_bytes, "max_bytes", lo=1)
        if len(raw) > max_bytes:
            raise ValueError(f"PNG size {len(raw)} exceeds max_bytes={max_bytes}")

    if len(raw) < 8 or raw[:8] != _PNG_SIG:
        raise ValueError("Invalid PNG signature")

    pos = 8
    seen_ihdr = False
    seen_plte = False
    seen_trns = False
    seen_idat = False
    idat_closed = False
    seen_iend = False

    width = height = bit_depth = color_type = interlace = 0
    palette_entries = 0
    idat_chunks: List[bytes] = []
    chunk_count = 0

    while pos < len(raw):
        if pos + 12 > len(raw):
            raise ValueError("Truncated PNG chunk header")
        length = struct.unpack(">I", raw[pos : pos + 4])[0]
        if length > 0x7FFFFFFF:
            raise ValueError("PNG chunk length exceeds 2^31 - 1")
        ctype = raw[pos + 4 : pos + 8]
        data_start = pos + 8
        data_end = data_start + length
        crc_end = data_end + 4
        if crc_end > len(raw):
            raise ValueError("Truncated PNG chunk payload/CRC")
        cdata = raw[data_start:data_end]
        crc_stored = struct.unpack(">I", raw[data_end:crc_end])[0]
        pos = crc_end
        chunk_count += 1

        try:
            ctype_ascii = ctype.decode("ascii")
        except UnicodeDecodeError as exc:
            raise ValueError("Non-ASCII PNG chunk type") from exc
        if _PNG_CHUNK_TYPE_RE.fullmatch(ctype_ascii) is None:
            raise ValueError(f"Invalid PNG chunk type bytes: {ctype!r}")

        crc_calc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
        if crc_calc != crc_stored:
            raise ValueError(f"PNG CRC mismatch in chunk {ctype_ascii}")

        # Unknown critical chunk rejection ((ctype[0] & 0x20) == 0)
        if (ctype[0] & 0x20) == 0 and ctype not in _PNG_CRITICAL_KNOWN:
            raise ValueError(f"Unknown critical PNG chunk rejected: {ctype_ascii}")

        if chunk_count == 1:
            if ctype != b"IHDR":
                raise ValueError(f"First PNG chunk must be IHDR, got {ctype_ascii}")

        if seen_iend:
            raise ValueError("Trailing PNG chunks after IEND")

        if seen_idat and ctype != b"IDAT":
            idat_closed = True

        if ctype == b"IHDR":
            if seen_ihdr:
                raise ValueError("Duplicate IHDR chunk")
            if length != 13:
                raise ValueError(f"Invalid IHDR length: {length}")
            width, height, bit_depth, color_type, comp_m, filt_m, interlace = struct.unpack(
                ">IIBBBBB", cdata
            )
            if width < 1 or width > 0x7FFFFFFF or height < 1 or height > 0x7FFFFFFF:
                raise ValueError("Invalid IHDR dimensions")
            if width * height > 100_000_000:
                raise ValueError("PNG pixel count exceeds safety limit")
            if comp_m != 0:
                raise ValueError(f"Invalid PNG compression method: {comp_m}")
            if filt_m != 0:
                raise ValueError(f"Invalid PNG filter method: {filt_m}")
            if interlace not in (0, 1):
                raise ValueError(f"Invalid PNG interlace method: {interlace}")
            if color_type not in _PNG_VALID_DEPTHS or bit_depth not in _PNG_VALID_DEPTHS[color_type]:
                raise ValueError(
                    f"Invalid PNG (color_type={color_type}, bit_depth={bit_depth}) combination"
                )
            if expected_size is not None and (width, height) != (exp_w, exp_h):
                raise ValueError(
                    f"PNG dimensions {(width, height)} != expected {(exp_w, exp_h)}"
                )
            seen_ihdr = True
        elif ctype == b"PLTE":
            if seen_plte:
                raise ValueError("Duplicate PLTE chunk")
            if seen_idat:
                raise ValueError("PLTE chunk after IDAT")
            if seen_trns:
                raise ValueError("tRNS chunk must follow PLTE whenever PLTE is present")
            if color_type in (0, 4):
                raise ValueError(f"PLTE chunk forbidden for color_type={color_type}")
            if length == 0 or (length % 3) != 0:
                raise ValueError(f"Invalid PLTE chunk length: {length}")
            palette_entries = length // 3
            if palette_entries > 256:
                raise ValueError(f"PLTE entry count exceeds 256: {palette_entries}")
            if color_type == 3 and palette_entries > (1 << bit_depth):
                raise ValueError(
                    f"PLTE entry count {palette_entries} exceeds 2^{bit_depth} for indexed PNG"
                )
            seen_plte = True
        elif ctype == b"tRNS":
            if seen_trns:
                raise ValueError("Duplicate tRNS chunk")
            if seen_idat:
                raise ValueError("tRNS chunk after IDAT")
            if color_type in (4, 6):
                raise ValueError(f"tRNS chunk forbidden for alpha color_type={color_type}")
            max_sample = 1 << bit_depth
            if color_type == 0:
                if length != 2:
                    raise ValueError(f"tRNS for color_type=0 must be 2 bytes, got {length}")
                gray_val = struct.unpack(">H", cdata)[0]
                if gray_val >= max_sample:
                    raise ValueError(
                        f"tRNS gray sample {gray_val} >= 2^{bit_depth}"
                    )
            elif color_type == 2:
                if length != 6:
                    raise ValueError(f"tRNS for color_type=2 must be 6 bytes, got {length}")
                r_v, g_v, b_v = struct.unpack(">HHH", cdata)
                if r_v >= max_sample or g_v >= max_sample or b_v >= max_sample:
                    raise ValueError(
                        f"tRNS RGB sample {(r_v, g_v, b_v)} >= 2^{bit_depth}"
                    )
            elif color_type == 3:
                if not seen_plte:
                    raise ValueError("tRNS for color_type=3 requires preceding PLTE chunk")
                if length < 1 or length > palette_entries:
                    raise ValueError(
                        f"tRNS length {length} invalid for palette_entries={palette_entries}"
                    )
            seen_trns = True
        elif ctype == b"IDAT":
            if idat_closed:
                raise ValueError("Non-consecutive IDAT chunks rejected")
            if color_type == 3 and not seen_plte:
                raise ValueError("Indexed PNG (color_type=3) missing required PLTE before IDAT")
            seen_idat = True
            idat_chunks.append(cdata)
        elif ctype == b"IEND":
            if length != 0:
                raise ValueError(f"IEND chunk must be empty, got {length} bytes")
            seen_iend = True

    if not seen_ihdr:
        raise ValueError("PNG missing IHDR chunk")
    if not seen_idat:
        raise ValueError("PNG missing IDAT chunk")
    if not seen_iend:
        raise ValueError("PNG missing IEND chunk")
    if pos != len(raw):
        raise ValueError("Trailing bytes after PNG IEND chunk")

    # Decompress IDAT stream strictly (reject truncated or trailing zlib data)
    comp_bytes = b"".join(idat_chunks)
    decomp = zlib.decompressobj()
    try:
        raw_img = decomp.decompress(comp_bytes)
        raw_img += decomp.flush()
    except zlib.error as exc:
        raise ValueError(f"PNG zlib decompression error: {exc}") from exc
    if not decomp.eof or len(decomp.unused_data) != 0:
        raise ValueError("PNG zlib stream incomplete or has trailing unused bytes")

    spp = _PNG_SAMPLES_PER_PIXEL[color_type]
    bpp = max(1, (spp * bit_depth + 7) // 8)

    if interlace == 0:
        stride = (width * spp * bit_depth + 7) // 8
        rows = _unfilter_scanlines(raw_img, width, height, bpp, stride=stride)
        if color_type == 3:
            _check_palette_bounds(rows, width, bit_depth, palette_entries)
    else:
        offset = 0
        for p_idx in range(7):
            pw, ph = _adam7_pass_dims(width, height, p_idx)
            if pw == 0 or ph == 0:
                continue
            stride = (pw * spp * bit_depth + 7) // 8
            need = ph * (1 + stride)
            if offset + need > len(raw_img):
                raise ValueError(f"Truncated Adam7 pass {p_idx} scanline data")
            pass_rows = _unfilter_scanlines(
                raw_img[offset : offset + need], pw, ph, bpp, stride=stride
            )
            if color_type == 3:
                _check_palette_bounds(pass_rows, pw, bit_depth, palette_entries)
            offset += need
        if offset != len(raw_img):
            raise ValueError(
                f"Adam7 decompressed byte length mismatch: consumed {offset} != {len(raw_img)}"
            )

    # Pillow verify() + load() whenever site packages are enabled (-S graceful fallback)
    pillow_checked = False
    try:
        from PIL import Image  # type: ignore
    except ImportError:
        if not sys.flags.no_site:
            raise ValueError("Pillow (PIL) is required for PNG verification when site packages are enabled")
    else:
        try:
            with Image.open(io.BytesIO(raw)) as im_v:
                im_v.verify()
            with Image.open(io.BytesIO(raw)) as im_l:
                im_l.load()
                if im_l.size != (width, height):
                    raise ValueError(
                        f"Pillow decoded size {im_l.size} != IHDR size {(width, height)}"
                    )
        except ValueError:
            raise
        except Exception as exc:
            raise ValueError(f"Pillow PNG verification/load failed: {exc}") from exc
        pillow_checked = True

    return {
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
        "interlace": interlace,
        "bytes": len(raw),
        "pillow_checked": pillow_checked,
    }


# ---------------------------------------------------------------------------
# Strict .git validator, SHA256SUMS verifier, and zero-exclusion repo inventory
# ---------------------------------------------------------------------------


def _raise_walk_error(err: OSError) -> None:
    raise ValueError(f"Unreadable directory during inventory scan: {err}") from err


def _validate_git_ref_name(ref_name: str) -> str:
    """Validate a git reference name rejecting trailing '.', '.lock', '..', control chars, etc."""
    require_strict_str(ref_name, "ref_name", non_empty=True)
    if ref_name.startswith("/") or ref_name.endswith("/") or "//" in ref_name:
        raise ValueError(f"Invalid git ref slash structure: {ref_name!r}")
    if ".." in ref_name or "@{" in ref_name:
        raise ValueError(f"Invalid git ref sequence ('..' or '@{{'): {ref_name!r}")
    if ref_name.endswith(".") or ref_name.endswith(".lock"):
        raise ValueError(f"Git ref must not end with '.' or '.lock': {ref_name!r}")
    if ref_name == "@":
        raise ValueError("Git ref must not be '@'")
    for ch in ref_name:
        cp = ord(ch)
        if cp <= 0x20 or cp >= 0x7F or ch in _GIT_REF_FORBIDDEN_CHARS:
            raise ValueError(f"Forbidden character U+{cp:04X} in git ref: {ref_name!r}")
    parts = ref_name.split("/")
    for comp in parts:
        if not comp:
            raise ValueError(f"Empty component in git ref: {ref_name!r}")
        if comp.startswith(".") or comp.endswith(".") or comp.endswith(".lock"):
            raise ValueError(f"Invalid component {comp!r} in git ref: {ref_name!r}")
        if comp == "@":
            raise ValueError(f"Invalid '@' component in git ref: {ref_name!r}")
    return ref_name


def validate_git_dir(repo_root: str) -> Dict[str, Any]:
    """
    Strictly validate .git directory inside repo_root:
      - Strict top-level allowlist for standard single-repo entries
      - HEAD ref rejecting trailing '.', '.lock', '..'
      - [core] section in config
      - .git/objects/info/ allowlist, .git/objects/pack/ allowlist, .git/objects/xx/<38hex>
      - Every loose ref under .git/refs/ validated with _validate_git_ref_name
      - Reject symlinks, non-regular files, unreadable subtrees, and .py files anywhere in .git/
    """
    root_resolved = resolve_existing_dir_path(repo_root)
    git_dir = os.path.join(root_resolved, ".git")
    try:
        st_git = os.lstat(git_dir)
    except FileNotFoundError:
        return {"present": False}
    except OSError as exc:
        raise ValueError(f"Cannot lstat .git: {exc}") from exc

    if stat.S_ISLNK(st_git.st_mode) or not stat.S_ISDIR(st_git.st_mode):
        raise ValueError(".git must be a real directory (symlinks and gitfiles rejected)")

    # Validate top-level entries against strict standard-layout allowlist
    try:
        top_entries = sorted(os.listdir(git_dir))
    except OSError as exc:
        raise ValueError(f"Cannot list .git directory: {exc}") from exc

    top_set = set(top_entries)
    for req_entry in ("HEAD", "config", "objects", "refs"):
        if req_entry not in top_set:
            raise ValueError(f".git missing required entry: {req_entry}")

    for name in top_entries:
        full = os.path.join(git_dir, name)
        st = os.lstat(full)
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink rejected in .git: {name}")
        if stat.S_ISDIR(st.st_mode):
            if name not in _GIT_TOP_ALLOWED_DIRS:
                raise ValueError(f"Disallowed top-level .git directory: {name}")
        elif stat.S_ISREG(st.st_mode):
            if name not in _GIT_TOP_ALLOWED_FILES:
                raise ValueError(f"Disallowed top-level .git file: {name}")
        else:
            raise ValueError(f"Non-regular/non-dir entry rejected in .git: {name}")

    # Recursive walk of all of .git: reject symlinks, non-regular files, unreadable subtrees, .py/.pyc/__pycache__
    total_files = 0
    for dirpath, dirnames, filenames in os.walk(
        git_dir, topdown=True, onerror=_raise_walk_error, followlinks=False
    ):
        # Verify readability of dirpath explicitly
        try:
            os.listdir(dirpath)
        except OSError as exc:
            raise ValueError(f"Unreadable .git subdirectory: {dirpath}") from exc
        for d in dirnames:
            dfull = os.path.join(dirpath, d)
            dst = os.lstat(dfull)
            if stat.S_ISLNK(dst.st_mode):
                raise ValueError(f"Symlink directory rejected inside .git: {dfull}")
            if not stat.S_ISDIR(dst.st_mode):
                raise ValueError(f"Non-directory entry in dirnames inside .git: {dfull}")
            if d == "__pycache__" or d.casefold().endswith(".py"):
                raise ValueError(f"Forbidden directory name inside .git: {dfull}")
        for fn in filenames:
            ffull = os.path.join(dirpath, fn)
            fst = os.lstat(ffull)
            if stat.S_ISLNK(fst.st_mode):
                raise ValueError(f"Symlink file rejected inside .git: {ffull}")
            if not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Non-regular file rejected inside .git: {ffull}")
            low = fn.casefold()
            if low.endswith(".py") or low.endswith(".pyc") or low.endswith(".pyo"):
                raise ValueError(f"Python file rejected inside .git: {ffull}")
            total_files += 1

    # Validate .git/HEAD
    head_raw = read_regular_file_bytes(os.path.join(git_dir, "HEAD"))
    head_text = decode_strict_utf8_lf(head_raw, require_trailing_lf=True, source_name=".git/HEAD")
    head_lines = split_lf_lines(head_text)
    if len(head_lines) != 1:
        raise ValueError(".git/HEAD must contain exactly one line")
    head_line = head_lines[0]
    if head_line.startswith("ref: "):
        ref_target = head_line[5:]
        if not ref_target.startswith("refs/"):
            raise ValueError(f".git/HEAD symbolic ref must start with 'refs/': {ref_target!r}")
        _validate_git_ref_name(ref_target)
    elif _HEX_40_RE.fullmatch(head_line) is None and _HEX_64_RE.fullmatch(head_line) is None:
        raise ValueError(f".git/HEAD has invalid target: {head_line!r}")

    # Validate .git/config contains [core]
    cfg_raw = read_regular_file_bytes(os.path.join(git_dir, "config"))
    cfg_text = decode_strict_utf8_lf(
        cfg_raw, require_trailing_lf=False, allow_tabs=True, source_name=".git/config"
    )
    cfg_lines = split_lf_lines(cfg_text)
    if not any(_GIT_CORE_HEADER_RE.fullmatch(ln.strip()) is not None for ln in cfg_lines):
        raise ValueError(".git/config missing required [core] section")

    # Validate .git/objects/
    obj_dir = os.path.join(git_dir, "objects")
    for name in sorted(os.listdir(obj_dir)):
        full = os.path.join(obj_dir, name)
        st = os.lstat(full)
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Non-directory entry rejected in .git/objects: {name}")
        if name == "info":
            for iname in sorted(os.listdir(full)):
                ifull = os.path.join(full, iname)
                ist = os.lstat(ifull)
                if stat.S_ISREG(ist.st_mode):
                    if iname not in _GIT_OBJECTS_INFO_ALLOWED_FILES:
                        raise ValueError(f"Disallowed file in .git/objects/info/: {iname}")
                elif stat.S_ISDIR(ist.st_mode):
                    if iname not in _GIT_OBJECTS_INFO_ALLOWED_DIRS:
                        raise ValueError(f"Disallowed directory in .git/objects/info/: {iname}")
                    for gname in sorted(os.listdir(ifull)):
                        gfull = os.path.join(ifull, gname)
                        gst = os.lstat(gfull)
                        if not stat.S_ISREG(gst.st_mode):
                            raise ValueError(f"Non-regular file in .git/objects/info/commit-graphs: {gname}")
                        if gname != "commit-graph-chain" and _GRAPH_FILE_RE.fullmatch(gname) is None:
                            raise ValueError(f"Disallowed file in .git/objects/info/commit-graphs: {gname}")
                else:
                    raise ValueError(f"Invalid entry in .git/objects/info/: {iname}")
        elif name == "pack":
            for pname in sorted(os.listdir(full)):
                pfull = os.path.join(full, pname)
                pst = os.lstat(pfull)
                if not stat.S_ISREG(pst.st_mode):
                    raise ValueError(f"Non-regular entry in .git/objects/pack/: {pname}")
                if pname != "multi-pack-index" and _PACK_FILE_RE.fullmatch(pname) is None:
                    raise ValueError(f"Disallowed file in .git/objects/pack/: {pname}")
        elif _HEX_2_RE.fullmatch(name) is not None:
            for oname in sorted(os.listdir(full)):
                ofull = os.path.join(full, oname)
                ost = os.lstat(ofull)
                if not stat.S_ISREG(ost.st_mode):
                    raise ValueError(f"Non-regular entry in .git/objects/{name}/: {oname}")
                if _HEX_38_RE.fullmatch(oname) is None:
                    raise ValueError(f"Invalid loose object filename in .git/objects/{name}/: {oname}")
        else:
            raise ValueError(f"Disallowed entry in .git/objects/: {name}")

    # Validate EVERY loose ref (and ref directory) beneath .git/refs/
    refs_dir = os.path.join(git_dir, "refs")
    loose_refs = 0
    for dirpath, dirnames, filenames in os.walk(
        refs_dir, topdown=True, onerror=_raise_walk_error, followlinks=False
    ):
        for dn in sorted(dirnames):
            dfull = os.path.join(dirpath, dn)
            rel_d = os.path.relpath(dfull, refs_dir)
            _validate_git_ref_name("refs/" + rel_d.replace(os.sep, "/"))
        for fn in sorted(filenames):
            ffull = os.path.join(dirpath, fn)
            rel = os.path.relpath(ffull, refs_dir)
            ref_name = "refs/" + rel.replace(os.sep, "/")
            _validate_git_ref_name(ref_name)
            r_raw = read_regular_file_bytes(ffull)
            r_text = decode_strict_utf8_lf(r_raw, require_trailing_lf=True, source_name=f".git/{ref_name}")
            r_lines = split_lf_lines(r_text)
            if len(r_lines) != 1:
                raise ValueError(f"Loose ref .git/{ref_name} must be single-line")
            r_line = r_lines[0]
            if r_line.startswith("ref: "):
                _validate_git_ref_name(r_line[5:])
            elif _HEX_40_RE.fullmatch(r_line) is None and _HEX_64_RE.fullmatch(r_line) is None:
                raise ValueError(f"Invalid OID/ref content in .git/{ref_name}")
            loose_refs += 1

    return {"present": True, "total_files": total_files, "loose_refs": loose_refs}


def scan_repo_inventory(repo_root: str) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    """
    Fail-closed zero-exclusion recursive inventory scan of repo_root.
    Validates .git separately if present, rejects symlinks, non-regular files,
    unreadable subtrees, extra/untracked files, case/Unicode mismatches, and extra dirs.
    """
    root_resolved = resolve_existing_dir_path(repo_root)
    found_files: List[str] = []
    found_dirs: List[str] = []

    for dirpath, dirnames, filenames in os.walk(
        root_resolved, topdown=True, onerror=_raise_walk_error, followlinks=False
    ):
        rel_dir = os.path.relpath(dirpath, root_resolved)
        is_root = rel_dir == "."
        if is_root and ".git" in dirnames:
            # Validate .git strictly and exclude .git metadata from tracked inventory
            validate_git_dir(root_resolved)
            dirnames.remove(".git")
        elif is_root and ".git" in filenames:
            # .git as a file/symlink is rejected by validate_git_dir
            validate_git_dir(root_resolved)

        dirnames.sort()
        filenames.sort()
        for d in dirnames:
            dfull = os.path.join(dirpath, d)
            dst = os.lstat(dfull)
            if stat.S_ISLNK(dst.st_mode):
                raise ValueError(f"Symlink directory rejected in repository: {dfull}")
            if not stat.S_ISDIR(dst.st_mode):
                raise ValueError(f"Non-directory entry rejected in repository: {dfull}")
            rel_d = d if is_root else f"{rel_dir.replace(os.sep, '/')}/{d}"
            found_dirs.append(rel_d)

        for fn in filenames:
            ffull = os.path.join(dirpath, fn)
            fst = os.lstat(ffull)
            if stat.S_ISLNK(fst.st_mode):
                raise ValueError(f"Symlink file rejected in repository: {ffull}")
            if not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Non-regular file rejected in repository: {ffull}")
            rel_f = fn if is_root else f"{rel_dir.replace(os.sep, '/')}/{fn}"
            found_files.append(rel_f)

    found_dirs_t = tuple(sorted(found_dirs))
    found_files_t = tuple(sorted(found_files))

    if found_dirs_t != EXPECTED_REPO_DIRS:
        extra_d = sorted(set(found_dirs_t) - set(EXPECTED_REPO_DIRS))
        missing_d = sorted(set(EXPECTED_REPO_DIRS) - set(found_dirs_t))
        raise ValueError(f"Repository directory inventory mismatch (missing={missing_d}, extra={extra_d})")

    if found_files_t != EXPECTED_REPO_FILES:
        extra_f = sorted(set(found_files_t) - set(EXPECTED_REPO_FILES))
        missing_f = sorted(set(EXPECTED_REPO_FILES) - set(found_files_t))
        raise ValueError(f"Repository file inventory mismatch (missing={missing_f}, extra={extra_f})")

    return found_dirs_t, found_files_t


def is_path_inside_repo(dir_path: str, repo_root: str) -> bool:
    """
    Determine whether resolved dir_path is equal to or inside repo_root using BOTH:
      1. Ancestor (st_dev, st_ino) samefile identity walking up to '/'.
      2. NFC/NFD casefolded prefix containment.
    """
    d_res = resolve_existing_dir_path(dir_path)
    r_res = resolve_existing_dir_path(repo_root)
    r_st = os.lstat(r_res)
    r_id = (r_st.st_dev, r_st.st_ino)

    # Walk ancestors via (st_dev, st_ino)
    cur = d_res
    while True:
        st = os.lstat(cur)
        if (st.st_dev, st.st_ino) == r_id:
            return True
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent

    # Also check NFC and NFD casefolded path containment
    for norm in ("NFC", "NFD"):
        d_norm = unicodedata.normalize(norm, d_res).casefold()
        r_norm = unicodedata.normalize(norm, r_res).casefold()
        if d_norm == r_norm or d_norm.startswith(r_norm + "/"):
            return True
    return False


def collect_protected_inodes(repo_root: str) -> Set[Tuple[int, int]]:
    """Collect (st_dev, st_ino) for every file and directory inside repo_root (including .git/)."""
    root_resolved = resolve_existing_dir_path(repo_root)
    inodes: Set[Tuple[int, int]] = set()
    rst = os.lstat(root_resolved)
    inodes.add((rst.st_dev, rst.st_ino))
    for dirpath, dirnames, filenames in os.walk(
        root_resolved, topdown=True, onerror=_raise_walk_error, followlinks=False
    ):
        for name in dirnames + filenames:
            full = os.path.join(dirpath, name)
            st = os.lstat(full)
            inodes.add((st.st_dev, st.st_ino))
    return inodes


def verify_sha256sums_and_pins(
    repo_root: str,
    *,
    bytes_cache: Dict[str, bytes],
) -> Dict[str, Any]:
    """
    Verify sorted LF-only SHA256SUMS, pinned IMMUTABLE_RELEASE_SHA256 digests,
    .zenodo.json closed schema, PNG integrity, and zero-exclusion repository inventory
    using the shared single-read bytes_cache.
    """
    if type(bytes_cache) is not dict:
        raise ValueError("bytes_cache must be a dict")
    root_resolved = resolve_existing_dir_path(repo_root)

    # 1. Fail-closed zero-exclusion repository inventory + .git validation
    dirs_t, files_t = scan_repo_inventory(root_resolved)

    # 2. Strict .zenodo.json validation (via bytes_cache)
    zenodo_raw = read_regular_file_bytes(
        os.path.join(root_resolved, ".zenodo.json"), bytes_cache=bytes_cache
    )
    zenodo_obj = parse_strict_json(zenodo_raw, source_name=".zenodo.json")
    validate_zenodo_json(zenodo_obj)

    # 3. Parse & verify sorted LF-only SHA256SUMS
    sums_path = os.path.join(root_resolved, "SHA256SUMS")
    sums_raw = read_regular_file_bytes(sums_path, bytes_cache=bytes_cache)
    sums_text = decode_strict_utf8_lf(sums_raw, require_trailing_lf=True, source_name="SHA256SUMS")
    sums_lines = split_lf_lines(sums_text)
    if not sums_lines:
        raise ValueError("SHA256SUMS is empty")

    listed_paths: List[str] = []
    listed_digests: Dict[str, str] = {}
    for line_no, line in enumerate(sums_lines, 1):
        m = _SHA256_LINE_RE.fullmatch(line)
        if m is None:
            raise ValueError(f"SHA256SUMS line {line_no}: malformed entry")
        digest, rel_path = m.group(1), m.group(2)
        if rel_path == "SHA256SUMS":
            raise ValueError("SHA256SUMS must not list itself")
        if rel_path in listed_digests:
            raise ValueError(f"SHA256SUMS duplicate path: {rel_path}")
        listed_paths.append(rel_path)
        listed_digests[rel_path] = digest

    if listed_paths != sorted(listed_paths):
        raise ValueError("SHA256SUMS entries are not in strict ascending sorted order")

    if tuple(listed_paths) != EXPECTED_SHA256SUMS_FILES:
        missing = sorted(set(EXPECTED_SHA256SUMS_FILES) - set(listed_paths))
        extra = sorted(set(listed_paths) - set(EXPECTED_SHA256SUMS_FILES))
        raise ValueError(f"SHA256SUMS file set mismatch (missing={missing}, extra={extra})")

    # 4. Verify every SHA256SUMS entry using bytes_cache
    for rel_path in EXPECTED_SHA256SUMS_FILES:
        full_path = os.path.join(root_resolved, *rel_path.split("/"))
        raw = read_regular_file_bytes(full_path, bytes_cache=bytes_cache)
        actual_hex = sha256_hex(raw)
        if actual_hex != listed_digests[rel_path]:
            raise ValueError(
                f"SHA256SUMS mismatch for {rel_path}: expected {listed_digests[rel_path]}, got {actual_hex}"
            )

    # 5. Verify all pinned immutable release digests (from bytes_cache)
    for rel_path, expected_hex in sorted(IMMUTABLE_RELEASE_SHA256.items()):
        full_path = os.path.join(root_resolved, *rel_path.split("/"))
        raw = read_regular_file_bytes(full_path, bytes_cache=bytes_cache)
        actual_hex = sha256_hex(raw)
        if actual_hex != expected_hex:
            raise ValueError(
                f"Pinned immutable digest mismatch for {rel_path}: expected {expected_hex}, got {actual_hex}"
            )

    # 6. Full PNG validation on shipped canonical figures (from bytes_cache)
    png_results: Dict[str, Dict[str, Any]] = {}
    for rel_path, exp_size in sorted(CANONICAL_FIGURE_SPECS.items()):
        full_path = os.path.join(root_resolved, *rel_path.split("/"))
        raw = read_regular_file_bytes(full_path, bytes_cache=bytes_cache)
        png_results[rel_path] = validate_png_bytes(
            raw, expected_size=exp_size, max_bytes=150 * 1024
        )

    return {
        "inventory_dirs": len(dirs_t),
        "inventory_files": len(files_t),
        "sha256sums_verified": len(EXPECTED_SHA256SUMS_FILES),
        "immutable_pins_verified": len(IMMUTABLE_RELEASE_SHA256),
        "zenodo_version": zenodo_obj["version"],
        "png_verified": png_results,
    }
