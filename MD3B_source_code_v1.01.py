# BBB permeability simulation program
# This program simulates blood-brain barrier (BBB) permeability for various compounds using umbrella sampling data.
# Authors: Emmanuel Orfanakis and Vassilios Myrianthopoulos - National and Kapodistrian University of Athens, Department of Pharmacy, Panepistimiopolis Zografou, Greece.
# Version: 1.01
# Distributed under MIT License.
import numpy as np
import glob
import os
import re
import sys
import argparse
import subprocess
import queue
import threading
import multiprocessing
from concurrent.futures import ProcessPoolExecutor, TimeoutError as FuturesTimeoutError
from concurrent.futures.process import BrokenProcessPool

# Lazy-loaded heavy modules (skipped in multiprocessing worker spawns to avoid ~3-4s startup overhead)
_curve_fit = None
tk = None
tkfont = None
filedialog = None
messagebox = None
ttk = None
plt = None
FigureCanvasTkAgg = None
Image = None


def _ensure_gui_imports():
    """Import Tkinter, matplotlib.pyplot, and PIL lazily when the GUI starts."""
    global tk, tkfont, filedialog, messagebox, ttk, plt, FigureCanvasTkAgg, Image
    if tk is not None:
        return
    import tkinter as _tk
    import tkinter.font as _tkfont
    from tkinter import filedialog as _filedialog, messagebox as _messagebox, ttk as _ttk
    import matplotlib.pyplot as _plt
    from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg as _FigureCanvasTkAgg
    from PIL import Image as _Image
    tk = _tk
    tkfont = _tkfont
    filedialog = _filedialog
    messagebox = _messagebox
    ttk = _ttk
    plt = _plt
    FigureCanvasTkAgg = _FigureCanvasTkAgg
    Image = _Image


if sys.platform == 'win32':
    try:
        import ctypes
        from ctypes import wintypes as _wintypes

        _user32 = ctypes.windll.user32
        _gdi32 = ctypes.windll.gdi32
        _dwmapi = ctypes.windll.dwmapi

        _GCLP_HBRBACKGROUND = -10
        _GCL_STYLE = -26
        _CS_VREDRAW = 0x0001
        _CS_HREDRAW = 0x0002
        _DWMWA_TRANSITIONS_FORCEDISABLED = 3

        _user32.GetClassLongPtrW.argtypes = [_wintypes.HWND, ctypes.c_int]
        _user32.GetClassLongPtrW.restype = ctypes.c_void_p
        _user32.SetClassLongPtrW.argtypes = [_wintypes.HWND, ctypes.c_int, ctypes.c_void_p]
        _user32.SetClassLongPtrW.restype = ctypes.c_void_p
        _user32.GetParent.argtypes = [_wintypes.HWND]
        _user32.GetParent.restype = _wintypes.HWND
        _gdi32.CreateSolidBrush.argtypes = [_wintypes.COLORREF]
        _gdi32.CreateSolidBrush.restype = ctypes.c_void_p
        _dwmapi.DwmSetWindowAttribute.argtypes = [
            _wintypes.HWND,
            _wintypes.DWORD,
            ctypes.c_void_p,
            _wintypes.DWORD,
        ]
        _dwmapi.DwmSetWindowAttribute.restype = ctypes.c_long

        _win32_brush_cache = {}

        def _set_win32_class_bg(widget, bg_hex='#fafafa'):
            """Configure safe Win32 class background brush and DWM transition attribute (no WndProc/RWX injection)."""
            try:
                h_hex = bg_hex.lstrip('#')
                if len(h_hex) == 6:
                    r, g, b = int(h_hex[0:2], 16), int(h_hex[2:4], 16), int(h_hex[4:6], 16)
                    cref = (b << 16) | (g << 8) | r
                    brush = _win32_brush_cache.get(cref)
                    if not brush:
                        brush = _gdi32.CreateSolidBrush(cref)
                        _win32_brush_cache[cref] = brush
                else:
                    brush = None

                hwnd = widget.winfo_id()
                if not hwnd:
                    return
                if brush:
                    _user32.SetClassLongPtrW(hwnd, _GCLP_HBRBACKGROUND, brush)
                c_style = _user32.GetClassLongPtrW(hwnd, _GCL_STYLE)
                if c_style and (c_style & (_CS_HREDRAW | _CS_VREDRAW)):
                    _user32.SetClassLongPtrW(hwnd, _GCL_STYLE, c_style & ~(_CS_HREDRAW | _CS_VREDRAW))

                if tk is not None and isinstance(widget, (tk.Tk, tk.Toplevel)):
                    parent_hwnd = _user32.GetParent(hwnd)
                    if parent_hwnd:
                        if brush:
                            _user32.SetClassLongPtrW(parent_hwnd, _GCLP_HBRBACKGROUND, brush)
                        t_style = _user32.GetClassLongPtrW(parent_hwnd, _GCL_STYLE)
                        if t_style and (t_style & (_CS_HREDRAW | _CS_VREDRAW)):
                            _user32.SetClassLongPtrW(parent_hwnd, _GCL_STYLE, t_style & ~(_CS_HREDRAW | _CS_VREDRAW))
                        val = ctypes.c_int(1)
                        _dwmapi.DwmSetWindowAttribute(
                            parent_hwnd,
                            _DWMWA_TRANSITIONS_FORCEDISABLED,
                            ctypes.byref(val),
                            ctypes.sizeof(val),
                        )
            except Exception:
                pass
    except Exception:
        def _set_win32_class_bg(widget, bg_hex='#fafafa'):
            pass
else:
    def _set_win32_class_bg(widget, bg_hex='#fafafa'):
        pass


def _copy_to_windows_clipboard(raw_bytes, cf_format):
    """Copy raw bytes to the Windows clipboard under the given CF_* format via ctypes."""
    if sys.platform != 'win32':
        raise OSError('Windows clipboard is only available on win32')
    import ctypes
    from ctypes import wintypes

    GMEM_MOVEABLE = 0x0002

    kernel32 = ctypes.WinDLL('kernel32', use_last_error=True)
    user32 = ctypes.WinDLL('user32', use_last_error=True)

    kernel32.GlobalAlloc.argtypes = [wintypes.UINT, ctypes.c_size_t]
    kernel32.GlobalAlloc.restype = wintypes.HGLOBAL
    kernel32.GlobalLock.argtypes = [wintypes.HGLOBAL]
    kernel32.GlobalLock.restype = ctypes.c_void_p
    kernel32.GlobalUnlock.argtypes = [wintypes.HGLOBAL]
    kernel32.GlobalUnlock.restype = wintypes.BOOL
    kernel32.GlobalFree.argtypes = [wintypes.HGLOBAL]
    kernel32.GlobalFree.restype = wintypes.HGLOBAL

    user32.OpenClipboard.argtypes = [wintypes.HWND]
    user32.OpenClipboard.restype = wintypes.BOOL
    user32.EmptyClipboard.argtypes = []
    user32.EmptyClipboard.restype = wintypes.BOOL
    user32.SetClipboardData.argtypes = [wintypes.UINT, wintypes.HANDLE]
    user32.SetClipboardData.restype = wintypes.HANDLE
    user32.CloseClipboard.argtypes = []
    user32.CloseClipboard.restype = wintypes.BOOL

    n_bytes = len(raw_bytes)
    hglobal = kernel32.GlobalAlloc(GMEM_MOVEABLE, n_bytes)
    if not hglobal:
        raise ctypes.WinError(ctypes.get_last_error())

    try:
        ptr = kernel32.GlobalLock(hglobal)
        if not ptr:
            raise ctypes.WinError(ctypes.get_last_error())
        try:
            ctypes.memmove(ptr, raw_bytes, n_bytes)
        finally:
            kernel32.GlobalUnlock(hglobal)

        if not user32.OpenClipboard(None):
            raise ctypes.WinError(ctypes.get_last_error())
        try:
            if not user32.EmptyClipboard():
                raise ctypes.WinError(ctypes.get_last_error())
            if not user32.SetClipboardData(int(cf_format), hglobal):
                raise ctypes.WinError(ctypes.get_last_error())
            # OS owns hglobal once SetClipboardData succeeds
            hglobal = None
        finally:
            user32.CloseClipboard()
    finally:
        if hglobal:
            kernel32.GlobalFree(hglobal)

# --- Introduction ---
if __name__ == '__main__':
    multiprocessing.freeze_support()  # required for worker processes in frozen (PyInstaller) Windows builds
    from colorama import Fore, Style, init as colorama_init
    colorama_init()
    # Clear the Terminal ('cls' for Windows, 'clear' for macOS/Linux)
    os.system('cls' if os.name == 'nt' else 'clear')
    print(f"{Fore.RED}---------------------------------------------------------------{Style.RESET_ALL}")
    print(f"{Fore.RED}BBB PERMEABILITY CALCULATION FROM UMBRELLA SAMPLING SIMULATIONS{Style.RESET_ALL}")
    print(f"{Fore.RED}             DERIVED BY GROMACS - Version 1.01                 {Style.RESET_ALL}")
    print(f"{Fore.RED}---------------------------------------------------------------{Style.RESET_ALL}")
    print()

def _console_logger(msg="", tag=None, bold=False):
    """Console logger compatible with GUI logger(msg, tag=..., bold=...) signature."""
    print(msg)

# --- Constants ---
# Boltzmann constant in GROMACS units: kJ/(mol*K)
KB = 0.0083144621 # kJ/(mol*K)
LOGBB_INTERCEPT_DEFAULT = 0.1725  # Intentionally kept at +0.1725 per author sign-off (note: Carpenter et al. 2014 Table 1 uses -0.1725; editable in GUI)
LOGBB_SLOPE_DEFAULT = 2.808
TARGET_BLOCKS_PER_WINDOW = 10
MIN_INTERVAL_POINTS = 1000
DEFAULT_INTERVAL_POINTS = 50000
DEFAULT_PH = 7.4
BLOCK_TAU_RATIO_WARN = 50

# File and simulation parameters
# Command-line flag: --smoke-test to run a quick check using existing umbrella files
parser = argparse.ArgumentParser(add_help=False)
parser.add_argument('--smoke-test', action='store_true', help='Run a quick smoke test using existing umbrella files')
args, _ = parser.parse_known_args()

# --- Helper Functions ---
def _read_xvg_columns_fallback(filepath):
    """Line-by-line parser fallback for .xvg files with mid-file comments, '&' blocks, or irregular rows."""
    col0 = []
    col1 = []
    with open(filepath, 'r', encoding='latin1', errors='replace') as fh:
        for line in fh:
            stripped = line.strip()
            if not stripped or stripped[0] in ('#', '@', '&'):
                continue
            parts = stripped.split()
            if len(parts) < 2:
                continue
            try:
                v0 = float(parts[0])
                v1 = float(parts[1])
            except ValueError:
                continue
            if np.isfinite(v0) and np.isfinite(v1):
                col0.append(v0)
                col1.append(v1)
    return np.asarray(col0, dtype=float), np.asarray(col1, dtype=float)


def read_xvg_columns(filepath):
    """Parse columns 0 and 1 from a GROMACS .xvg file, skipping blank, '#' and '@' lines."""
    with open(filepath, 'rb') as fh:
        data = fh.read()
    idx = 0
    n = len(data)
    while idx < n:
        nl = data.find(b'\n', idx)
        if nl == -1:
            nl = n
        p = idx
        while p < nl and data[p] in (32, 9, 13):  # space, tab, CR
            p += 1
        if p == nl or data[p] in (35, 64):  # empty, '#', '@'
            idx = nl + 1
        else:
            break
    body = data[idx:].strip()
    if not body:
        return np.empty(0, dtype=float), np.empty(0, dtype=float)

    if b'#' not in body and b'@' not in body and b'&' not in body and b'\n\n' not in body and b'\r\n\r\n' not in body:
        first_nl = body.find(b'\n')
        first_line = body if first_nl == -1 else body[:first_nl]
        ncols = len(first_line.split())
        n_lines = body.count(b'\n') + 1
        if ncols >= 2:
            try:
                text = body.decode('ascii')
                arr = np.fromstring(text, sep=' ', dtype=float)
                if arr.size == n_lines * ncols:
                    arr = arr.reshape(n_lines, ncols)
                    c0 = arr[:, 0]
                    c1 = arr[:, 1]
                    mask = np.isfinite(c0) & np.isfinite(c1)
                    return c0[mask].copy(), c1[mask].copy()
            except Exception:
                pass

    return _read_xvg_columns_fallback(filepath)

def detect_timestep_from_time(time_vals, fallback_dt=None):
    """Compute timestep dt (ps) from strictly increasing finite timestamps."""
    t = np.asarray(time_vals, dtype=float)
    t = t[np.isfinite(t)]
    if len(t) < 2:
        return fallback_dt
    diffs = np.diff(t)
    pos_diffs = diffs[np.isfinite(diffs) & (diffs > 0)]
    if len(pos_diffs) == 0:
        return fallback_dt
    dt_val = float(np.median(pos_diffs))
    return dt_val if (np.isfinite(dt_val) and dt_val > 0) else fallback_dt

def detect_pmf_energy_unit(filepath):
    """Inspect .xvg header (@ yaxis label, @ s0 legend) for kJ, kcal/kCal, or kT."""
    header_pat = re.compile(r'^@\s+(?:yaxis\s+label|s0\s+legend)\b(.*)$', re.IGNORECASE)
    kcal_pat = re.compile(r'\bkcal\b|kcal\s*/\s*mol|kcal\s+mol', re.IGNORECASE)
    kj_pat = re.compile(r'\bkj\b|kj\s*/\s*mol|kj\s+mol', re.IGNORECASE)
    kt_pat = re.compile(r'\bk_?b?\s*t\b|\bkt\b', re.IGNORECASE)
    try:
        with open(filepath, 'r', encoding='latin1', errors='replace') as fh:
            for line in fh:
                stripped = line.strip()
                if not stripped or stripped[0] == '#':
                    continue
                if stripped[0] != '@':
                    break
                m = header_pat.match(stripped)
                if not m:
                    continue
                text = m.group(1)
                if kcal_pat.search(text):
                    return 'kcal/mol'
                if kj_pat.search(text):
                    return 'kJ/mol'
                if kt_pat.search(text):
                    return 'kT'
    except Exception:
        return None
    return None

def convert_pmf_to_kj_mol(values, filepath, T, unit_override='Auto', logger=_console_logger, label='PMF'):
    """Convert raw PMF energy values to kJ/mol using unit_override or auto-detected .xvg headers."""
    if logger is print:
        logger = _console_logger
    vals = np.asarray(values, dtype=float)
    mode = (unit_override or 'Auto').strip().lower()
    if mode in ('kj/mol', 'kj'):
        logger(f"{label} energy unit (override): kJ/mol (no scaling)", tag='blue')
        return vals, 'kJ/mol'
    if mode in ('kcal/mol', 'kcal'):
        logger(f"{label} energy unit (override): kcal/mol (converting to kJ/mol via * 4.184)", tag='blue')
        return vals * 4.184, 'kcal/mol'
    if mode == 'kt':
        kbt = KB * T
        logger(f"{label} energy unit (override): kT (converting to kJ/mol via * kBT={kbt:.4f})", tag='blue')
        return vals * kbt, 'kT'

    detected = detect_pmf_energy_unit(filepath)
    if detected == 'kcal/mol':
        logger(f"Detected {label} energy unit: kcal/mol (converting to kJ/mol via * 4.184)", tag='blue')
        return vals * 4.184, 'kcal/mol'
    if detected == 'kJ/mol':
        logger(f"Detected {label} energy unit: kJ/mol (no scaling)", tag='blue')
        return vals, 'kJ/mol'
    if detected == 'kT':
        kbt = KB * T
        logger(f"Detected {label} energy unit: kT (converting to kJ/mol via * kBT={kbt:.4f})", tag='blue')
        return vals * kbt, 'kT'

    logger(
        f"{label} energy unit not found in header; defaulting to kJ/mol (gmx wham default, no scaling). "
        f"Use the PMF energy unit dropdown if your file is in kcal/mol.",
        tag='orange'
    )
    return vals, 'kJ/mol (default)'

def normalize_pmf_to_bulk(z_pos, g_kj_mol, bulk_z_cutoff=3.5, label='PMF', logger=_console_logger, tag='red'):
    """Normalize PMF to bulk water using |z| >= cutoff (two-sided) or z >= cutoff (single-sided)."""
    if logger is print:
        logger = _console_logger
    z = np.asarray(z_pos, dtype=float)
    g = np.asarray(g_kj_mol, dtype=float)
    if len(z) == 0:
        logger(f"WARNING: {label} contains no valid points; skipping bulk normalization.", tag='red', bold=True)
        return g, None

    z_min = float(np.min(z))
    z_max = float(np.max(z))
    cutoff = abs(float(bulk_z_cutoff))

    # Align single-leaflet threshold (0.1 nm) with detect_bilayer_domain so half-bilayer PMFs near z=0 aren't treated as two-sided
    if z_min < -0.1 and z_max > 0.1:
        bulk_mask = np.abs(z) >= cutoff
        zone_desc = f"|Z| >= {cutoff:.2f} nm"
    elif z_max <= 0.1 and z_min < -0.1:
        bulk_mask = z <= -cutoff
        zone_desc = f"Z <= -{cutoff:.2f} nm"
    else:
        bulk_mask = z >= cutoff
        zone_desc = f"Z >= {cutoff:.2f} nm"

    if not np.any(bulk_mask):
        logger(
            f"ERROR/WARNING: No {label} points fall in the bulk water zone ({zone_desc}; "
            f"PMF Z range is [{z_min:.2f}, {z_max:.2f}] nm). PMF was NOT bulk-normalized! "
            f"Adjust 'Bulk Z cutoff (nm)' to match your simulation box.",
            tag='red',
            bold=True,
        )
        return g, None

    bulk_reference = float(np.mean(g[bulk_mask]))
    g_norm = g - bulk_reference
    logger(f"{label} normalized to bulk ({zone_desc}, n={int(np.sum(bulk_mask))} pts). Reference: {bulk_reference:.2f} kJ/mol", tag=tag)
    return g_norm, bulk_reference

def detect_bilayer_domain(z_coords):
    """Classify window Z-coordinates as full bilayer [-L, L] or single leaflet ([0, L] or [-L, 0])."""
    z = np.asarray(z_coords, dtype=float)
    z = z[np.isfinite(z)]
    if len(z) == 0:
        return 'unknown', np.nan, np.nan
    z_min = float(np.min(z))
    z_max = float(np.max(z))
    if z_min >= -0.1 and z_max > 0.1:
        return 'half_bilayer_positive', z_min, z_max
    if z_max <= 0.1 and z_min < -0.1:
        return 'half_bilayer_negative', z_min, z_max
    return 'full_bilayer', z_min, z_max

def deduplicate_xy_sorted(x_vals, y_vals, drop_nonfinite_y=True):
    """Sort by x and average y at duplicate x coordinates to guarantee strictly increasing x."""
    x = np.asarray(x_vals, dtype=float)
    y = np.asarray(y_vals, dtype=float)
    if drop_nonfinite_y:
        mask = np.isfinite(x) & np.isfinite(y)
    else:
        mask = np.isfinite(x) & ~np.isnan(y)
    x = x[mask]
    y = y[mask]
    if len(x) == 0:
        return x, y
    order = np.argsort(x, kind='mergesort')
    x_sorted = x[order]
    y_sorted = y[order]
    uniq_x, inv = np.unique(x_sorted, return_inverse=True)
    if len(uniq_x) == len(x_sorted):
        return x_sorted, y_sorted
    y_avg = np.empty(len(uniq_x), dtype=float)
    for idx in range(len(uniq_x)):
        y_avg[idx] = float(np.mean(y_sorted[inv == idx]))
    return uniq_x, y_avg

def build_clamped_D_interpolator(z_vals, d_vals):
    """Build a strictly positive, boundary-clamped linear interpolator for D(z)."""
    from scipy.interpolate import interp1d
    z_u, d_u = deduplicate_xy_sorted(z_vals, d_vals, drop_nonfinite_y=True)
    pos_mask = np.isfinite(d_u) & (d_u > 0)
    z_u = z_u[pos_mask]
    d_u = d_u[pos_mask]
    if len(z_u) == 0:
        raise ValueError("No positive diffusion coefficients available for interpolation.")
    d_floor = float(np.finfo(float).tiny)
    if len(z_u) == 1:
        const_d = max(float(d_u[0]), d_floor)
        return lambda z_q: np.full_like(np.asarray(z_q, dtype=float), const_d, dtype=float)
    first_d = max(float(d_u[0]), d_floor)
    last_d = max(float(d_u[-1]), d_floor)
    base_interp = interp1d(
        z_u,
        d_u,
        kind='linear',
        bounds_error=False,
        fill_value=(first_d, last_d),
    )
    return lambda z_q: np.maximum(np.asarray(base_interp(z_q), dtype=float), d_floor)


def build_clamped_pmf_interpolator(z_vals, g_vals):
    """Build a boundary-clamped (no extrapolation) interpolator for G(z) and return (fn, z_min, z_max)."""
    from scipy.interpolate import interp1d
    z_u, g_u = deduplicate_xy_sorted(z_vals, g_vals, drop_nonfinite_y=True)
    if len(z_u) < 2:
        raise ValueError("PMF contains insufficient unique Z coordinates for interpolation.")
    kind = 'cubic' if len(z_u) >= 4 else 'linear'
    base_interp = interp1d(z_u, g_u, kind=kind, bounds_error=True)
    z_min = float(z_u[0])
    z_max = float(z_u[-1])
    return (lambda z_q: np.asarray(base_interp(np.clip(np.asarray(z_q, dtype=float), z_min, z_max)), dtype=float)), z_min, z_max


def build_integration_grid(z_lo, z_hi, target_dz=0.005, min_intervals=400, max_intervals=4000):
    """Build a dense uniform grid on [z_lo, z_hi] with an even interval count for exact composite Simpson's rule."""
    if not (np.isfinite(z_lo) and np.isfinite(z_hi) and z_hi > z_lo):
        raise ValueError(f"Invalid integration domain [{z_lo}, {z_hi}].")
    span = float(z_hi) - float(z_lo)
    n_intervals = min(max_intervals, max(min_intervals, int(np.ceil(span / target_dz))))
    if n_intervals % 2 == 1:
        n_intervals += 1
    return np.linspace(float(z_lo), float(z_hi), n_intervals + 1)

def run_convergence_diagnostics(
    df,
    *,
    species_label='dominant',
    d_col='D_nm2_ps',
    r_col='Resistivity',
    g_col='G_kJ_mol',
    tau_col='tau_ps',
    r2_col='R2',
    est_col='Estimates',
    interval_size_points=DEFAULT_INTERVAL_POINTS,
    dt_ps=None,
    max_simulation_time_ps=0.0,
    bulk_z_cutoff=3.5,
    domain_type='full_bilayer',
    peff_valid=True,
    use_optimized_interval=False,
    logger=_console_logger,
):
    """Run biophysical convergence diagnostics on window summaries for both valid and invalid runs."""
    import pandas as pd
    if logger is print:
        logger = _console_logger
    logger(f"\n--- Convergence Diagnostics ({species_label}) ---", tag='blue', bold=True)

    if dt_ps and dt_ps > 0:
        logger(f"Interval size used: {interval_size_points} points (~{interval_size_points * dt_ps:.1f} ps)", tag='blue')
    else:
        logger(f"Interval size used: {interval_size_points} points", tag='blue')

    if est_col in df.columns and df[est_col].notna().any():
        avg_estimates = float(df[est_col].mean())
        min_estimates = int(df[est_col].min())
        logger(f"Blocks per window: average={avg_estimates:.1f}, minimum={min_estimates}", tag='blue')
        if min_estimates < 5:
            logger("Warning: Some windows have very few estimates (<5 blocks). Results may be unreliable.", tag='red')

    # PMF statistics
    if g_col in df.columns and df[g_col].notna().any():
        cutoff_diag = abs(float(bulk_z_cutoff))
        if domain_type == 'full_bilayer':
            g_bulk = df.loc[df['Z_pos_nm'].abs() >= cutoff_diag, g_col].dropna()
            bulk_label = f"|Z|>={cutoff_diag:.2f}"
        elif domain_type == 'half_bilayer_negative':
            g_bulk = df.loc[df['Z_pos_nm'] <= -cutoff_diag, g_col].dropna()
            bulk_label = f"Z<=-{cutoff_diag:.2f}"
        else:
            g_bulk = df.loc[df['Z_pos_nm'] >= cutoff_diag, g_col].dropna()
            bulk_label = f"Z>={cutoff_diag:.2f}"
        if not g_bulk.empty:
            bulk_std = float(g_bulk.std(ddof=1)) if len(g_bulk) > 1 else 0.0
            logger(f"PMF in bulk region ({bulk_label}): mean={g_bulk.mean():.2f}, std={bulk_std:.2f} kJ/mol", tag='blue')
        logger(f"PMF range: min={df[g_col].min():.2f}, max={df[g_col].max():.2f} kJ/mol", tag='blue')

    # D(z) statistics and very low D(z) check
    very_low_d = df.iloc[0:0]
    if d_col in df.columns and df[d_col].notna().any():
        logger(f"D(z) range: min={df[d_col].min():.2e}, max={df[d_col].max():.2e} nm^2/ps", tag='blue')
        very_low_d = df[df[d_col] < 1e-4]
        if not very_low_d.empty:
            logger(f"\nWarning ({species_label}): {len(very_low_d)} windows have very low D(z) (<1e-4 nm^2/ps):", tag='red')
            for _, row in very_low_d.iterrows():
                tau_info = f", tau={row[tau_col]:.2f} ps" if (tau_col in row and pd.notna(row[tau_col])) else ""
                r2_info = f", R2={row[r2_col]:.3f}" if (r2_col in row and pd.notna(row[r2_col])) else ""
                est_info = f", blocks={int(row[est_col])}" if (est_col in row and pd.notna(row[est_col])) else ""
                logger(f"  Z={row['Z_pos_nm']:.2f} nm: D={row[d_col]:.2e}{tau_info}{r2_info}{est_info}", tag='red')
            logger("Low D(z) values may indicate insufficient sampling or poor ACF fit quality.", tag='red')

    # Resistivity statistics: negative-resistivity and >1000x-median outlier checks
    negative_R = df.iloc[0:0]
    high_R = df.iloc[0:0]
    if r_col in df.columns and df[r_col].notna().any():
        negative_R = df[df[r_col] < 0]
        if not negative_R.empty:
            logger(f"\nWarning ({species_label}): {len(negative_R)} windows have NEGATIVE resistivity:", tag='red')
            for _, row in negative_R.iterrows():
                g_info = f", G={row[g_col]:.2f} kJ/mol" if (g_col in row and pd.notna(row[g_col])) else ""
                d_info = f", D={row[d_col]:.2e}" if (d_col in row and pd.notna(row[d_col])) else ""
                logger(f"  Z={row['Z_pos_nm']:.2f} nm: R={row[r_col]:.2e}{g_info}{d_info}", tag='red')
            logger(
                "Since exp(ΔG / k_B T) > 0 for all finite ΔG, negative resistivity implies D(z) <= 0, "
                "which is physically impossible and indicates invalid or corrupted diffusion estimates.",
                tag='red',
            )

        logger(f"Resistivity range: min={df[r_col].min():.2e}, max={df[r_col].max():.2e}", tag='blue')

        median_R = df[r_col].median()
        if pd.notna(median_R) and np.isfinite(median_R) and median_R > 0:
            outlier_threshold = median_R * 1000.0
            high_R = df[df[r_col] > outlier_threshold]
            if not high_R.empty:
                logger(f"\nWarning ({species_label}): {len(high_R)} windows have extremely high resistivity (>1000× median):", tag='orange')
                for _, row in high_R.head(5).iterrows():
                    tau_info = f", tau={row[tau_col]:.2f} ps" if (tau_col in row and pd.notna(row[tau_col])) else ""
                    r2_info = f", R2={row[r2_col]:.3f}" if (r2_col in row and pd.notna(row[r2_col])) else ""
                    g_info = f", G={row[g_col]:.2f} kJ/mol" if (g_col in row and pd.notna(row[g_col])) else ""
                    d_info = f", D={row[d_col]:.2e}" if (d_col in row and pd.notna(row[d_col])) else ""
                    logger(f"  Z={row['Z_pos_nm']:.2f} nm: R={row[r_col]:.2e}{g_info}{d_info}{tau_info}{r2_info}", tag='orange')
                logger("High resistivity often occurs in membrane core where both energy barrier and friction are maximum.", tag='orange')
                logger("However, extreme outliers may indicate convergence issues in that specific window.", tag='orange')

    # Poor ACF fit quality (R2 < 0.8)
    poor_r2_windows = df.iloc[0:0]
    if r2_col in df.columns:
        poor_r2_windows = df[df[r2_col].notna() & (df[r2_col] < 0.8)]
        if not poor_r2_windows.empty:
            logger(f"• ({species_label}) {len(poor_r2_windows)} windows have poor ACF fit quality (R² < 0.8)", tag='orange')
            logger("  → Poor fits indicate unreliable tau estimation; consider longer sampling in these windows.", tag='orange')

    # Extreme correlation times (tau_z > 1000 ps)
    extreme_tau = df.iloc[0:0]
    if tau_col in df.columns:
        extreme_tau = df[df[tau_col].notna() & (df[tau_col] > 1000.0)]
        if not extreme_tau.empty:
            max_tau_val = float(extreme_tau[tau_col].max())
            logger(f"• ({species_label}) Extremely long correlation times detected (>1000 ps in {len(extreme_tau)} windows, up to {max_tau_val:.0f} ps)", tag='orange')
            logger("  → These windows require substantially longer sampling for convergence.", tag='orange')

    # Simulation length vs mean tau_z
    sim_tau_ratio = None
    if max_simulation_time_ps > 0 and tau_col in df.columns and df[tau_col].notna().any():
        mean_tau = float(df[tau_col].dropna().mean())
        if np.isfinite(mean_tau) and mean_tau > 0:
            sim_tau_ratio = max_simulation_time_ps / mean_tau
            if sim_tau_ratio < 20.0:
                logger(
                    f"• ({species_label}) Simulation length ({max_simulation_time_ps / 1000:.1f} ns) is only "
                    f"{sim_tau_ratio:.1f}× the mean correlation time ({mean_tau:.1f} ps)",
                    tag='red',
                )
                logger("  → Recommended: Simulation length should be >50× tau for reliable statistics.", tag='red')
            else:
                logger(
                    f"• ({species_label}) Overall simulation length is adequate ({sim_tau_ratio:.0f}× mean tau)",
                    tag='green',
                )

    if not peff_valid:
        if use_optimized_interval:
            logger("\n• Auto-optimization was used, but results are still invalid.", tag='orange')
            logger("  → More probable causes: insufficient simulation time, poor equilibration, or membrane instability.", tag='orange')
        else:
            logger(f"\n• Manual interval size was used ({interval_size_points} points).", tag='blue')
            logger("  → Try enabling auto-optimization to let the program determine the best interval.", tag='blue')

    logger("")
    return {
        'species': species_label,
        'n_very_low_d': int(len(very_low_d)),
        'n_negative_r': int(len(negative_R)),
        'n_high_r_outliers': int(len(high_R)),
        'n_poor_r2': int(len(poor_r2_windows)),
        'n_extreme_tau': int(len(extreme_tau)),
        'sim_length_to_mean_tau_ratio': sim_tau_ratio,
    }

def _acovf_fft(z, nlag):
    """Compute adjusted, demeaned sample autocovariance via FFT (matches statsmodels acovf(..., adjusted=True, demean=True, fft=True))."""
    n = len(z)
    z_dm = z - np.mean(z)
    nfft = 1 << (2 * n - 1).bit_length()
    f = np.fft.rfft(z_dm, n=nfft)
    power = f.real * f.real + f.imag * f.imag
    return np.fft.irfft(power, n=nfft)[:nlag + 1] / np.arange(n, n - nlag - 1, -1, dtype=float)


def calculate_tau_least_squares(z_data, dt, max_lag=None, cutoff_frac=0.05):
    """Estimate autocorrelation time tau by fitting C(t) = C(0) * exp(-t / tau) in linear space."""
    global _curve_fit
    if _curve_fit is None:
        from scipy.optimize import curve_fit as _cf
        _curve_fit = _cf
    z = np.asarray(z_data, dtype=float)
    z = z[np.isfinite(z)]
    if len(z) < 10 or np.ptp(z) == 0.0:
        return None, None

    nlag = len(z) // 2 if max_lag is None else min(int(max_lag), len(z) // 2)
    if nlag < 3:
        return None, None

    acov = _acovf_fft(z, nlag)
    c0 = acov[0]
    if not np.isfinite(c0) or c0 <= 0:
        return None, None

    below = np.where(acov < cutoff_frac * c0)[0]
    cutoff = int(below[0]) if len(below) > 0 else len(acov)
    if cutoff < 3:
        return None, None

    x_fit = np.arange(cutoff, dtype=float) * dt
    y_fit = acov[:cutoff]
    if not np.all(np.isfinite(y_fit)):
        return None, None

    def _exp_decay(t, tau):
        return c0 * np.exp(-t / tau)

    tau0 = max(float(np.sum(y_fit) * dt / c0), float(dt), 1e-12)
    try:
        popt, _ = _curve_fit(
            _exp_decay,
            x_fit,
            y_fit,
            p0=[tau0],
            bounds=(1e-12, np.inf),
        )
        tau = float(popt[0])
        if not np.isfinite(tau) or tau <= 0:
            return None, None
        y_pred = _exp_decay(x_fit, tau)
        ss_res = float(np.sum((y_fit - y_pred) ** 2))
        ss_tot = float(np.sum((y_fit - np.mean(y_fit)) ** 2))
        r_sq = float(1.0 - ss_res / ss_tot) if ss_tot > 0 else 0.0
        return tau, r_sq
    except Exception:
        return None, None

def recommend_interval_size(
    z_values,
    dt,
    target_blocks=TARGET_BLOCKS_PER_WINDOW,
    min_blocks=5,
    min_points=MIN_INTERVAL_POINTS,
    tau_mult=BLOCK_TAU_RATIO_WARN,
):
    """Estimate a reasonable interval size (in points) using the target-blocks rule (target_blocks_v3)."""
    if z_values is None or len(z_values) < 10:
        return None, None
    n_pts = len(z_values)
    tau, _ = calculate_tau_least_squares(z_values, dt)
    interval_points = max(n_pts // max(1, target_blocks), min(min_points, n_pts))
    if tau and tau > 0:
        min_for_tau = int(np.ceil((tau_mult * tau) / dt))
        if interval_points < min_for_tau:
            max_interval = max(interval_points, n_pts // max(1, min_blocks))
            interval_points = min(min_for_tau, max_interval)
    return int(interval_points), tau

def optimize_interval_size(files, dt=None, logger=_console_logger, mode='fast'):
    """
    Automatically determine optimal interval size by analyzing multiple trajectory files
    using the target-blocks rule (target_blocks_v3).

    Strategy:
    1. Sample files to capture the full correlation-time distribution (preserving slow membrane-core windows),
       detecting timestep dt dynamically per trajectory from the Time column.
    2. Start at max(min_length // TARGET_BLOCKS_PER_WINDOW, min(MIN_INTERVAL_POINTS, min_length)).
    3. If shorter than ceil(BLOCK_TAU_RATIO_WARN * p90_tau / dt), lengthen up to min_length // 5
       (down to 5 blocks/window) and warn if trajectories remain too short.
    4. Evaluate block-level ACF fit-quality diagnostics for the chosen interval.

    mode: 'fast' (fewer samples, quicker) or 'thorough' (more samples, slower but more reliable)
    Returns: (optimal_interval_points, diagnostic_info)
    """
    if logger is print:
        logger = _console_logger
    if not files:
        return None, None

    # Mode-dependent parameters
    if mode == 'thorough':
        file_sample_limit = 50
        quality_limit = 15
        blocks_to_check = 8
    else:  # fast
        file_sample_limit = 20
        quality_limit = 8
        blocks_to_check = 4

    logger(f"--- Auto-optimizing interval size ({mode} mode) ---", tag='blue')

    tau_estimates = []
    trajectory_lengths = []
    sampled_trajectories = []
    detected_dts = []

    # Sample files to capture full correlation time distribution
    sample_size = min(len(files), file_sample_limit)

    if len(files) <= sample_size:
        sample_files = files
    else:
        step = len(files) / sample_size
        sample_files = [files[int(i * step)] for i in range(sample_size)]

    logger(f"Analyzing {len(sample_files)} trajectory files...", tag='blue')

    for file_path in sample_files:
        try:
            time_vals, z_vals = read_xvg_columns(file_path)

            if len(z_vals) < 1000:
                continue

            file_dt = detect_timestep_from_time(time_vals, fallback_dt=dt)
            if not file_dt or file_dt <= 0:
                continue

            detected_dts.append(file_dt)
            trajectory_lengths.append(len(z_vals))
            sampled_trajectories.append((z_vals, file_dt))

            tau, _ = calculate_tau_least_squares(z_vals, file_dt)

            if tau and tau > 0:
                tau_estimates.append(tau)

        except Exception:
            continue

    if not tau_estimates or not trajectory_lengths or not sampled_trajectories or not detected_dts:
        logger(f"Could not auto-optimize interval. Using default {DEFAULT_INTERVAL_POINTS} points.", tag='orange')
        return DEFAULT_INTERVAL_POINTS, {'status': 'failed', 'reason': 'insufficient_data'}

    effective_dt = float(np.median(detected_dts))
    dt_min, dt_max = min(detected_dts), max(detected_dts)
    if dt_max - dt_min > 1e-6 * max(dt_max, 1e-12):
        logger(
            f"Warning: Sampled trajectories have differing timesteps (min={dt_min:g} ps, "
            f"max={dt_max:g} ps; median={effective_dt:g} ps).",
            tag='orange'
        )

    # Tau statistics for target-blocks sizing and reporting
    percentile_50_tau = np.percentile(tau_estimates, 50)
    percentile_75_tau = np.percentile(tau_estimates, 75)
    percentile_90_tau = np.percentile(tau_estimates, 90)
    median_tau = np.median(tau_estimates)
    max_tau = max(tau_estimates)
    mean_tau = np.mean(tau_estimates)
    min_length = min(trajectory_lengths)

    # ----- Target-blocks sizing rule (target_blocks_v3) -----
    min_blocks_floor = 5
    base_interval = max(min_length // TARGET_BLOCKS_PER_WINDOW, min(MIN_INTERVAL_POINTS, min_length))
    optimal_interval = int(base_interval)
    min_interval_for_tau = int(np.ceil((BLOCK_TAU_RATIO_WARN * percentile_90_tau) / effective_dt))
    max_interval_by_floor = max(optimal_interval, min_length // min_blocks_floor)
    trajectory_too_short = False

    if optimal_interval < min_interval_for_tau:
        if min_interval_for_tau <= max_interval_by_floor:
            optimal_interval = int(min_interval_for_tau)
            logger(
                f"Interval lengthened from {base_interval} to {optimal_interval} points "
                f"(~{optimal_interval * effective_dt:.1f} ps) to meet >={BLOCK_TAU_RATIO_WARN}x p90 tau "
                f"({percentile_90_tau:.2f} ps).",
                tag='orange'
            )
        else:
            optimal_interval = int(max_interval_by_floor)
            trajectory_too_short = True
            achieved_ratio = (optimal_interval * effective_dt) / percentile_90_tau if percentile_90_tau > 0 else 0.0
            logger(
                f"Warning: Trajectories are too short to achieve >={BLOCK_TAU_RATIO_WARN}x p90 tau "
                f"({percentile_90_tau:.2f} ps) with at least {min_blocks_floor} blocks/window. "
                f"Lengthened interval to {optimal_interval} points (~{optimal_interval * effective_dt:.1f} ps, "
                f"{achieved_ratio:.1f}x p90 tau, {min_length // optimal_interval} blocks/window). "
                f"Consider longer simulations.",
                tag='orange'
            )

    # ----- Block-level fit-quality diagnostics -----
    quality_sample_size = min(len(sampled_trajectories), quality_limit)
    if len(sampled_trajectories) <= quality_sample_size:
        quality_trajectories = sampled_trajectories
    else:
        step_q = len(sampled_trajectories) / quality_sample_size
        quality_trajectories = [sampled_trajectories[int(i * step_q)] for i in range(quality_sample_size)]

    def evaluate_block_quality(interval_points, trajectories):
        total_blocks = 0
        valid_blocks = 0
        good_fit_blocks = 0
        blocks_per_traj = []

        for z_vals, traj_dt in trajectories:
            n_blocks = len(z_vals) // interval_points
            blocks_per_traj.append(n_blocks)
            if n_blocks <= 0:
                continue

            max_blocks_to_check = min(n_blocks, blocks_to_check)
            if max_blocks_to_check == 1:
                starts = [0]
            else:
                max_start = len(z_vals) - interval_points
                stride = max(1, max_start // (max_blocks_to_check - 1))
                starts = [idx * stride for idx in range(max_blocks_to_check)]

            for start in starts:
                segment = z_vals[start:start + interval_points]
                if len(segment) < interval_points:
                    continue
                total_blocks += 1
                tau_val, r_sq_val = calculate_tau_least_squares(segment, traj_dt)
                if tau_val and tau_val > 0:
                    valid_blocks += 1
                    if r_sq_val is not None and r_sq_val >= 0.8:
                        good_fit_blocks += 1

        if total_blocks == 0:
            return {
                'interval': interval_points,
                'total_blocks_checked': 0,
                'valid_fraction': 0.0,
                'good_fit_fraction': 0.0,
                'median_blocks': 0,
            }

        valid_fraction = valid_blocks / total_blocks
        good_fit_fraction = (good_fit_blocks / valid_blocks) if valid_blocks > 0 else 0.0
        median_blocks = int(np.median(blocks_per_traj)) if blocks_per_traj else 0

        return {
            'interval': interval_points,
            'total_blocks_checked': total_blocks,
            'valid_fraction': valid_fraction,
            'good_fit_fraction': good_fit_fraction,
            'median_blocks': median_blocks,
        }

    block_quality = evaluate_block_quality(optimal_interval, quality_trajectories)

    # Tau variability warning
    tau_std = np.std(tau_estimates)
    tau_cv = tau_std / mean_tau if mean_tau > 0 else 0

    diagnostic = {
        'status': 'success',
        'dt_ps': effective_dt,
        'median_tau_ps': median_tau,
        'percentile_50_tau_ps': percentile_50_tau,
        'percentile_75_tau_ps': percentile_75_tau,
        'percentile_90_tau_ps': percentile_90_tau,
        'max_tau_ps': max_tau,
        'mean_tau_ps': mean_tau,
        'tau_std_ps': tau_std,
        'tau_cv': tau_cv,
        'tau_range': (min(tau_estimates), max(tau_estimates)),
        'trajectory_lengths': trajectory_lengths,
        'optimal_interval': optimal_interval,
        'blocks_per_window': min_length // optimal_interval if optimal_interval > 0 else 0,
        'samples_analyzed': len(tau_estimates),
        'method': 'target_blocks_v3',
        'trajectory_too_short': trajectory_too_short,
        'block_quality': block_quality,
    }

    logger(f"Analyzed {len(tau_estimates)} files (detected dt={effective_dt:g} ps):", tag='blue')
    logger(f"  Correlation time (tZ): median={median_tau:.2f} ps, p75={percentile_75_tau:.2f} ps, p90={percentile_90_tau:.2f} ps, max={max_tau:.2f} ps", tag='blue')

    if tau_cv > 0.5:
        logger(f"  Warning: High tau variability (CV={tau_cv:.2f}). Some windows may have convergence issues.", tag='orange')
        logger(f"  Consider longer simulations if results are unreliable.", tag='orange')

    logger(f"  Trajectory length: {min_length} - {max(trajectory_lengths)} points", tag='blue')
    logger(
        f"  Block fit diagnostics: valid={block_quality['valid_fraction']:.2f}, "
        f"good-fit={block_quality['good_fit_fraction']:.2f}, "
        f"median_blocks={block_quality['median_blocks']}",
        tag='blue'
    )
    logger(f"  Optimal interval: {optimal_interval} points (~{optimal_interval * effective_dt:.1f} ps) [target-blocks v3]", tag='green', bold=True)
    logger(f"  Expected blocks/window: {min_length // optimal_interval if optimal_interval > 0 else 0}", tag='blue')
    logger("", tag='blue')

    return optimal_interval, diagnostic

def _estimate_window_D(file_path, interval_size_points, fallback_dt=None):
    """Read one umbrella trajectory and compute block-wise D = var(z) / tau estimates.

    Pure function (no logging, no shared state) so it can run in a worker process.
    Returns a dict with the raw per-block estimates; aggregation and logging happen in the caller.
    """
    out = {'path': file_path, 'error': None, 'dt': None, 'D': [], 'tau': [], 'r2': [],
           'avg_z': None, 'last_time': None}
    try:
        time_vals, z_values = read_xvg_columns(file_path)
        file_dt = detect_timestep_from_time(time_vals, fallback_dt=fallback_dt)
        out['dt'] = file_dt
        if not file_dt or file_dt <= 0:
            return out
        if len(time_vals) > 0:
            out['last_time'] = float(time_vals[-1])
        if len(z_values) > 0:
            out['avg_z'] = float(np.mean(z_values))
        interval_size = int(interval_size_points)
        if interval_size <= 0:
            raise ValueError(f"invalid interval size {interval_size_points}")
        for i in range(0, len(z_values) - interval_size + 1, interval_size):
            segment = z_values[i: i + interval_size]
            tau, r_sq = calculate_tau_least_squares(segment, file_dt)
            if tau and tau > 0:
                out['D'].append(float(np.var(segment, ddof=1) / tau))
                out['tau'].append(float(tau))
                if r_sq is not None and np.isfinite(r_sq):
                    out['r2'].append(float(r_sq))
    except Exception as e:
        out['error'] = f"{type(e).__name__}: {e}"
    return out


def _default_worker_count(n_tasks):
    """Number of worker processes: BBB_MAX_WORKERS env override, else (CPU count - 1), capped by task count."""
    env_val = os.environ.get('BBB_MAX_WORKERS', '').strip()
    if env_val:
        try:
            n = int(env_val)
        except ValueError:
            n = 0
    else:
        n = max(1, (os.cpu_count() or 2) - 1)  # leave one core for the GUI
    if sys.platform == 'win32':
        n = min(n, 61)  # ProcessPoolExecutor limit on Windows
    return max(1, min(n, n_tasks))


_WIN_PARALLEL_MIN_BYTES = 25 * 1024 * 1024  # 25 MB: avoid ~1.3s Windows spawn cost on small jobs


def _shutdown_pool(pool_holder):
    """Shut down a held ProcessPoolExecutor if present and clear the holder."""
    if pool_holder and pool_holder[0] is not None:
        try:
            pool_holder[0].shutdown(wait=False, cancel_futures=True)
        except Exception:
            pass
        pool_holder[0] = None


def _iter_window_results(files, interval_size_points, fallback_dt=None, stop_event=None,
                         logger=_console_logger, max_workers=None, pool_holder=None):
    """Yield _estimate_window_D results for each file, in the original file order.

    Files are processed in parallel worker processes. Falls back to serial processing for
    very small jobs, when BBB_MAX_WORKERS=1, or if the process pool cannot be started/breaks.
    On Windows, jobs smaller than _WIN_PARALLEL_MIN_BYTES run serially unless max_workers or
    BBB_MAX_WORKERS is explicitly set. If pool_holder (a 1-element list [executor]) is
    provided, a created ProcessPoolExecutor is stored in it and kept alive for reuse.
    Stops early (without yielding further results) when stop_event is set; the caller should
    check stop_event after the loop.
    """
    if logger is print:
        logger = _console_logger
    files = list(files)
    explicit_workers = (max_workers is not None) or bool(os.environ.get('BBB_MAX_WORKERS', '').strip())
    n_workers = max_workers or _default_worker_count(len(files))

    def _serial(remaining):
        for path in remaining:
            if stop_event and stop_event.is_set():
                return
            yield _estimate_window_D(path, interval_size_points, fallback_dt)

    reusing_pool = (pool_holder is not None and pool_holder[0] is not None)
    if not reusing_pool:
        if n_workers <= 1 or len(files) < 3:
            yield from _serial(files)
            return
        if sys.platform == 'win32' and not explicit_workers:
            total_bytes = 0
            for p in files:
                try:
                    total_bytes += os.path.getsize(p)
                except OSError:
                    pass
            if total_bytes < _WIN_PARALLEL_MIN_BYTES:
                yield from _serial(files)
                return
        try:
            executor = ProcessPoolExecutor(max_workers=n_workers)
        except Exception as e:
            logger(f"Parallel processing unavailable ({e}); processing windows serially.", tag='orange')
            yield from _serial(files)
            return
        if pool_holder is not None:
            pool_holder[0] = executor
        logger(f"Processing {len(files)} umbrella windows in parallel on {n_workers} worker processes.", tag='blue')
    else:
        executor = pool_holder[0]
        logger(f"Processing {len(files)} umbrella windows in parallel (reusing {n_workers}-worker pool).", tag='blue')

    next_idx = 0
    keep_pool = (pool_holder is not None)
    try:
        futures = [executor.submit(_estimate_window_D, p, interval_size_points, fallback_dt) for p in files]
        for next_idx, fut in enumerate(futures):
            while True:
                if stop_event and stop_event.is_set():
                    keep_pool = False
                    return
                try:
                    res = fut.result(timeout=0.25)
                    break
                except FuturesTimeoutError:
                    continue
            yield res
        next_idx = len(files)
    except BrokenProcessPool as e:
        keep_pool = False
        logger(f"Worker process pool failed ({e}); finishing remaining windows serially.", tag='orange')
        executor.shutdown(wait=False, cancel_futures=True)
        executor = None
        if pool_holder is not None:
            pool_holder[0] = None
        yield from _serial(files[next_idx:])
    finally:
        if executor is not None and not keep_pool:
            executor.shutdown(wait=False, cancel_futures=True)
            if pool_holder is not None and pool_holder[0] is executor:
                pool_holder[0] = None


def _warn_neutral_D_fallback(logger, reason):
    """Log a prominent warning when the charged-form D(z) is substituted for the neutral form."""
    logger("")
    logger("!" * 76, tag='orange', bold=True)
    logger(f"WARNING: Neutral-form D(z) unavailable ({reason}).", tag='orange', bold=True)
    logger("Using the CHARGED-form D(z) profile for the neutral form as a fallback.", tag='orange', bold=True)
    logger(
        "This assumes D_n(z) = D_c(z), which is generally not valid inside the membrane; "
        "R_n(z) and the corrected Peff/LogBB may be biased. Provide neutral umbrella trajectories for a rigorous result.",
        tag='orange',
    )
    logger("!" * 76, tag='orange', bold=True)
    logger("")


def _process_umbrella_windows(
    files,
    interval_size_points,
    *,
    ref_dt=None,
    compare_dt=None,
    species_label='main',
    col_suffix='',
    log_full_path=False,
    stop_event=None,
    logger=_console_logger,
    pool_holder=None,
):
    """Process a list of umbrella trajectories into a deduplicated, Z-sorted summary DataFrame."""
    import pandas as pd
    if logger is print:
        logger = _console_logger

    d_col = f'D_nm2_ps{col_suffix}'
    tau_col = f'tau_ps{col_suffix}'
    est_col = f'Estimates{col_suffix}'
    se_col = f'Std_Error{col_suffix}'
    r2_col = f'R2{col_suffix}'
    dt_col = f'dt_ps{col_suffix}'

    summaries = []
    observed_dts = []
    all_tau_estimates = []
    max_time_ps = 0.0
    dt_mismatch_warned = False
    is_neutral = (species_label == 'neutral')
    fallback_dt = ref_dt if ref_dt is not None else compare_dt

    for win_res in _iter_window_results(
        files,
        interval_size_points,
        fallback_dt,
        stop_event=stop_event,
        logger=logger,
        pool_holder=pool_holder,
    ):
        file_path = win_res['path']
        base_name = os.path.basename(file_path)
        logger(f"Processing: {file_path if log_full_path else base_name}")
        try:
            if win_res['error'] is not None:
                raise RuntimeError(win_res['error'])
            file_dt = win_res['dt']
            if not file_dt or file_dt <= 0:
                logger(f"  > Could not determine valid timestep dt for {base_name}; skipping.", tag='orange')
                continue
            observed_dts.append(file_dt)
            if ref_dt is None:
                ref_dt = file_dt
                if is_neutral and compare_dt and abs(file_dt - compare_dt) > 1e-6 * max(file_dt, compare_dt):
                    logger(
                        f"  Warning: Neutral trajectory {base_name} timestep (dt={file_dt:g} ps) differs from "
                        f"ionized reference timestep ({compare_dt:g} ps). Using per-file dt={file_dt:g} ps.",
                        tag='orange',
                    )
            elif abs(file_dt - ref_dt) > 1e-6 * max(file_dt, ref_dt):
                prefix_label = 'neutral file ' if is_neutral else ''
                ref_label = '' if is_neutral else 'reference '
                logger(
                    f"  Warning: Timestep mismatch in {prefix_label}{base_name} (dt={file_dt:g} ps vs {ref_label}{ref_dt:g} ps). "
                    f"Using per-file dt={file_dt:g} ps.",
                    tag='orange',
                )
                dt_mismatch_warned = True

            file_D = win_res['D']
            file_tau = win_res['tau']
            file_r2 = win_res['r2']
            if file_D:
                final_D = float(np.mean(file_D))
                final_tau = float(np.mean(file_tau))
                avg_z = win_res['avg_z']
                n_est = len(file_D)
                std_err = float(np.std(file_D, ddof=1) / np.sqrt(n_est)) if n_est > 1 else 0.0
                mean_r2 = round(float(np.mean(file_r2)), 4) if file_r2 else None
                summaries.append({
                    'File': file_path,
                    'Z_pos_nm': avg_z,
                    d_col: final_D,
                    tau_col: round(final_tau, 4),
                    est_col: n_est,
                    se_col: std_err,
                    r2_col: mean_r2,
                    dt_col: file_dt,
                })
                all_tau_estimates.extend(file_tau)
                if win_res['last_time'] is not None:
                    max_time_ps = max(max_time_ps, win_res['last_time'])
                logger(f"processing, {base_name}, success, average D {final_D:.4e} (from {n_est} sample)", tag='green')
                block_ps = interval_size_points * file_dt
                if block_ps < BLOCK_TAU_RATIO_WARN * final_tau:
                    logger(
                        f"  Warning ({base_name}, Z={avg_z:.2f} nm): block length ({block_ps:.1f} ps) "
                        f"< {BLOCK_TAU_RATIO_WARN}x tau ({final_tau:.2f} ps; ratio={block_ps / final_tau:.1f}x).",
                        tag='orange',
                    )
            elif not is_neutral:
                logger(f"  > No valid estimates for {base_name}")
        except Exception as e:
            if is_neutral:
                logger(f"Error processing neutral umbrella file {base_name}: {e}", tag='red')
            else:
                logger(f"  > Error processing {base_name}: {e}")

    if stop_event and stop_event.is_set():
        return None, {'stopped': True, 'median_dt': ref_dt, 'max_time_ps': max_time_ps, 'all_tau_estimates': all_tau_estimates}

    median_dt = float(np.median(observed_dts)) if observed_dts else compare_dt
    if observed_dts and dt_mismatch_warned:
        scope_label = 'neutral trajectories' if is_neutral else 'trajectories'
        logger(
            f"Warning: Differing timesteps detected across {scope_label} "
            f"(min={min(observed_dts):g} ps, max={max(observed_dts):g} ps, median={median_dt:g} ps).",
            tag='orange',
        )

    if not summaries:
        return None, {'stopped': False, 'median_dt': median_dt, 'max_time_ps': max_time_ps, 'all_tau_estimates': all_tau_estimates}

    df = pd.DataFrame(summaries).sort_values(by='Z_pos_nm').reset_index(drop=True)
    if df['Z_pos_nm'].duplicated().any():
        if not is_neutral:
            dup_count = int(df['Z_pos_nm'].duplicated().sum())
            logger(
                f"Warning: {dup_count} duplicate window Z coordinate(s) detected; averaging identical Z coordinates prior to interpolation/integration.",
                tag='orange',
            )
        df = (
            df.groupby('Z_pos_nm', as_index=False, sort=True)
            .agg({
                'File': 'first',
                d_col: 'mean',
                tau_col: 'mean',
                est_col: 'sum',
                se_col: 'mean',
                r2_col: 'mean',
                dt_col: 'mean',
            })
            .sort_values(by='Z_pos_nm')
            .reset_index(drop=True)
        )
    if se_col not in df.columns:
        df[se_col] = 0.0
    df[se_col] = df[se_col].fillna(0.0)
    return df, {'stopped': False, 'median_dt': median_dt, 'max_time_ps': max_time_ps, 'all_tau_estimates': all_tau_estimates}


def run_simulation(folder, T, pmf_path=None, pmf_neutral_path=None, pKa=None, is_acid=False, is_base=False, monitor=True, logger=_console_logger, stop_event=None, max_files=None, ionized_folder=None, neutral_folder=None, regression_intercept=LOGBB_INTERCEPT_DEFAULT, regression_slope=LOGBB_SLOPE_DEFAULT, interval_size_points=DEFAULT_INTERVAL_POINTS, optimize_mode='fast', pmf_energy_unit='Auto', bulk_z_cutoff=3.5, symmetrized_half_bilayer=False, pH=DEFAULT_PH):
    """Run the BBB diffusion/PMF processing and return results and matplotlib Figures.
    logger(msg) will be called for progress updates. stop_event is a threading.Event that may be set to request early termination.
    max_files limits the number of umbrella files processed (useful for smoke-tests).
    pmf_path: PMF for ion species (when acid/base) or neutral species (when neither)
    pmf_neutral_path: PMF for neutral species (required only when pKa correction is applied)
    is_acid: True if compound is an acid (for Henderson-Hasselbalch)
    is_base: True if compound is a base (for Henderson-Hasselbalch)
    ionized_folder: Path to ionized subfolder (if applicable)
    neutral_folder: Path to neutral subfolder (if applicable)
    """
    import pandas as pd
    from scipy.integrate import simpson
    from matplotlib.figure import Figure
    if logger is print:
        logger = _console_logger
    logger(f"\n============================================================================", tag='cyan', bold=True)
    logger(f"--- Starting BBB permeability calculation with neutralization correction ---", tag='cyan', bold=True)
    logger(f"============================================================================\n", tag='cyan', bold=True)
    logger("")
    compound_display = os.path.basename(folder.rstrip(os.sep)) or folder
    logger(f"Starting simulation for {compound_display} in:", tag='blue')
    logger(f"  Folder: {folder}", tag='orange')
    logger("")
    logger(f"Simulation temperature: {T} K", tag='blue', bold=True)
    logger("")
    if pKa is not None and pmf_path is None:
        logger("PMF file is required for acid/base correction when pKa is provided.")
        return None

    # Validate acid/base selection (mutually exclusive) and pKa-correction inputs
    is_acid = bool(is_acid)
    is_base = bool(is_base)
    if is_acid and is_base:
        logger("Error: compound cannot be flagged as both acid and base. Select exactly one.", tag='red', bold=True)
        return None
    if pKa is not None:
        try:
            pKa = float(pKa)
            if not np.isfinite(pKa):
                raise ValueError
        except (TypeError, ValueError):
            logger(f"Error: invalid pKa value '{pKa}'. Provide a finite number.", tag='red', bold=True)
            return None
    try:
        pH = float(pH)
        if not (np.isfinite(pH) and 0.0 <= pH <= 14.0):
            raise ValueError
    except (TypeError, ValueError):
        logger(f"Error: invalid pH value '{pH}'. Provide a finite number in [0, 14].", tag='red', bold=True)
        return None
    pka_correction_requested = is_acid or is_base
    pka_correction_possible = pka_correction_requested and (pKa is not None) and bool(pmf_neutral_path)
    if pka_correction_requested and not pka_correction_possible:
        missing = []
        if pKa is None:
            missing.append('pKa value')
        if not pmf_neutral_path:
            missing.append('neutral-species PMF')
        logger(
            f"Warning: {'acid' if is_acid else 'base'} correction requested but missing {' and '.join(missing)}. "
            "pKa correction will be SKIPPED; reported Peff/LogBB refer to the ionized form only.",
            tag='orange',
            bold=True,
        )
    
    common_expression = 'umbrella'
    files = []
    if ionized_folder and os.path.isdir(ionized_folder):
        try:
            all_entries = os.listdir(ionized_folder)
            # Only process umbrella sampling trajectory files (e.g., *pullx.xvg); skip PMF .xvg
            files = [
                os.path.join(ionized_folder, f)
                for f in all_entries
                if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())
            ]
            logger(f"Looking for pullx/umbrella .xvg files in ionized folder:", tag='blue') 
            logger(f"{ionized_folder}", tag='orange')
            logger("")
        except Exception as e:
            logger(f"Error listing ionized folder '{ionized_folder}': {e}", tag='red')
            return None
    elif neutral_folder and os.path.isdir(neutral_folder):
        try:
            all_entries = os.listdir(neutral_folder)
            # Only process umbrella sampling trajectory files (e.g., *pullx.xvg); skip PMF .xvg
            files = [
                os.path.join(neutral_folder, f)
                for f in all_entries
                if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())
            ]
            logger(f"Looking for pullx/umbrella .xvg files in neutral folder:", tag='blue') 
            logger(f"{neutral_folder}", tag='orange')
        except Exception as e:
            logger(f"Error listing neutral folder '{neutral_folder}': {e}", tag='red')
            return None
    else:
        try:
            all_entries = os.listdir(folder)
            files = [os.path.join(folder, f) for f in all_entries if f.endswith('.xvg') and common_expression in f]
            logger(f"Looking for umbrella .xvg files in main folder:", tag='blue') 
            logger(f"{folder}", tag='orange')
        except Exception as e:
            logger(f"Error listing folder '{folder}': {e}", tag='red')
            return None
    if max_files:
        files = files[:max_files]
    if not files:
        logger("No umbrella .xvg files found in the selected folder.", tag='blue')
        return None

    all_files_summary = []
    time_step_of_simulation = None
    file_tau_estimates = []
    max_simulation_time_ps = 0

    # Probe initial timestep & total simulation time from first readable trajectory
    for probe_path in files:
        try:
            t_probe, _ = read_xvg_columns(probe_path)
            if len(t_probe) >= 2:
                dt_probe = detect_timestep_from_time(t_probe)
                if dt_probe and dt_probe > 0:
                    time_step_of_simulation = dt_probe
                    max_simulation_time_ps = float(t_probe[-1])
                    break
        except Exception:
            continue

    # Auto-optimize interval size if requested (interval_size_points == 0 means "auto")
    use_optimized_interval = (interval_size_points == 0)
    if use_optimized_interval:
        logger("")
        optimized_interval, opt_diag = optimize_interval_size(files, logger=logger, mode=optimize_mode)
        if isinstance(opt_diag, dict) and opt_diag.get('dt_ps'):
            time_step_of_simulation = float(opt_diag['dt_ps'])
        if optimized_interval:
            interval_size_points = optimized_interval
            logger(f"Using auto-optimized interval: {interval_size_points} points", tag='green', bold=True)
        else:
            interval_size_points = DEFAULT_INTERVAL_POINTS
            logger(f"Auto-optimization failed. Using default: {interval_size_points} points", tag='orange')
        logger("")
    else:
        # User manually specified interval - validate and warn if needed
        if time_step_of_simulation:
            logger(f"Using user-specified interval: {interval_size_points} points (~{interval_size_points * time_step_of_simulation:.1f} ps)", tag='blue')
        else:
            logger(f"Using user-specified interval: {interval_size_points} points", tag='blue')
        logger("")

    if time_step_of_simulation:
        logger(f"Detected timestep: {time_step_of_simulation:g} ps, Total MD time: {max_simulation_time_ps / 1000:.2f} ns", tag='blue', bold=True)
        logger("")

    shared_pool = [None]
    pool_arg = shared_pool if pka_correction_possible else None
    summary_df, main_meta = _process_umbrella_windows(
        files,
        interval_size_points,
        ref_dt=time_step_of_simulation,
        compare_dt=time_step_of_simulation,
        species_label='main',
        col_suffix='',
        log_full_path=bool(ionized_folder and os.path.isdir(ionized_folder)),
        stop_event=stop_event,
        logger=logger,
        pool_holder=pool_arg,
    )
    if main_meta['stopped']:
        _shutdown_pool(shared_pool)
        logger('Stop requested. Exiting loop.', tag='blue')
        return None
    if main_meta['median_dt']:
        time_step_of_simulation = main_meta['median_dt']
    file_tau_estimates = main_meta['all_tau_estimates']
    max_simulation_time_ps = max(max_simulation_time_ps, main_meta['max_time_ps'])

    if summary_df is None or summary_df.empty:
        _shutdown_pool(shared_pool)
        logger('No data processed successfully. Aborting.')
        return None

    figs = []
    graph_names = []

    # Create D(z) figure for the currently processed species (ionized or dominant)
    is_dual_form = bool(is_acid or is_base)
    fig1 = Figure(figsize=(3.5, 2.5))
    ax1 = fig1.add_subplot(111)
    try:
        summary_df['D_float'] = summary_df['D_nm2_ps'].astype(float)
        ax1.errorbar(summary_df['Z_pos_nm'], summary_df['D_float'], yerr=summary_df['Std_Error'], fmt='-o', color='#5AA2E2', ecolor='#5AA2E2', capsize=3, linewidth=2)
        if is_dual_form:
            ax1.set_title('Local diffusion coefficient of ionized form', fontsize=9)
        else:
            ax1.set_title('Local diffusion coefficient D(Z) profile', fontsize=9)
        ax1.set_xlabel('Z-position (nm)', fontsize=8)
        ax1.set_ylabel('D (nm^2/ps)', fontsize=8)
        ax1.tick_params(labelsize=7)
        ax1.grid(True, which='both', ls='-', alpha=0.5)
        fig1.tight_layout(pad=0.5)
    except Exception as e:
        logger(f"Plotting D(z) failed: {e}")
    figs.append(fig1)
    primary_prefix = 'Ionized' if is_dual_form else ('Neutral' if (neutral_folder and not ionized_folder) else 'Single')
    graph_names.append(f'{primary_prefix}_D_profile')

    # Handle PMF
    if not pmf_path:
        search_pattern = os.path.join(folder, f"PMF_*.xvg")
        found = glob.glob(search_pattern)
        pmf_path = found[0] if found else None
        if pmf_path:
            logger(f"Found PMF: {pmf_path}")
        else:
            logger('No PMF found in folder. Skipping PMF-related steps.')

    pmf_df = None
    pmf_interp = None
    pmf_z_min = np.nan
    pmf_z_max = np.nan
    fig2 = None
    neutral_plot_df = None
    if pmf_path:
        try:
            z_pmf_raw, g_pmf_raw = read_xvg_columns(pmf_path)
            if len(z_pmf_raw) < 2:
                raise ValueError(f"PMF file '{pmf_path}' contains insufficient valid data points.")
            g_pmf_kj, _ = convert_pmf_to_kj_mol(
                g_pmf_raw, pmf_path, T, unit_override=pmf_energy_unit, logger=logger, label='PMF'
            )
            g_pmf_kj, _ = normalize_pmf_to_bulk(
                z_pmf_raw, g_pmf_kj, bulk_z_cutoff=bulk_z_cutoff, label='PMF', logger=logger, tag='red'
            )
            z_pmf_u, g_pmf_u = deduplicate_xy_sorted(z_pmf_raw, g_pmf_kj)
            if len(z_pmf_u) < 2:
                raise ValueError(f"PMF file '{pmf_path}' contains insufficient unique Z coordinates.")
            pmf_df_local = pd.DataFrame({'Z_pos': z_pmf_u, 'G_kJ_mol': g_pmf_u})

            pmf_interp, pmf_z_min, pmf_z_max = build_clamped_pmf_interpolator(
                pmf_df_local['Z_pos'], pmf_df_local['G_kJ_mol']
            )
            z_win_arr = summary_df['Z_pos_nm'].to_numpy(dtype=float)
            n_out = int(np.sum((z_win_arr < pmf_z_min - 1e-6) | (z_win_arr > pmf_z_max + 1e-6)))
            if n_out > 0:
                logger(
                    f"Warning: {n_out} umbrella window(s) lie outside the PMF Z range "
                    f"[{pmf_z_min:.2f}, {pmf_z_max:.2f}] nm. PMF values at those windows are clamped (no extrapolation) "
                    f"and permeability integration is restricted to the overlapping Z domain.",
                    tag='orange',
                    bold=True,
                )
            summary_df['G_kJ_mol'] = pmf_interp(summary_df['Z_pos_nm'])

            fig2 = Figure(figsize=(3.5,2.5))
            ax2 = fig2.add_subplot(111)
            ax2.plot(pmf_df_local['Z_pos'], pmf_df_local['G_kJ_mol'], label='PMF Profile', linestyle='-', color='#5AA2E2', linewidth=2)
            if is_dual_form:
                ax2.set_title('Potential of mean force of ionized form', fontsize=9)
            else:
                ax2.set_title('Potential of mean force (PMF)', fontsize=9)
            ax2.set_xlabel('Z-position (nm)', fontsize=8)
            ax2.set_ylabel('Free Energy G (kJ/mol)', fontsize=8)
            ax2.tick_params(labelsize=7)
            ax2.axhline(y=0, color='red', linestyle=':', linewidth=1.2)
            ax2.grid(True, linestyle='--', alpha=0.7)
            fig2.tight_layout(pad=0.5)

            pmf_df = pmf_df_local
        except Exception as e:
            logger(f"Failed to process PMF: {e}")
    if fig2 is not None:
        figs.append(fig2)
        graph_names.append(f'{primary_prefix}_PMF')

    # Detect bilayer integration domain ([-L, L] full bilayer vs. [0, L] / [-L, 0] single leaflet)
    domain_type, domain_z_min, domain_z_max = detect_bilayer_domain(summary_df['Z_pos_nm'].values)
    resistance_multiplier = 2.0 if symmetrized_half_bilayer else 1.0
    if domain_type == 'full_bilayer':
        logger(f"Detected integration domain: full bilayer (Z in [{domain_z_min:.2f}, {domain_z_max:.2f}] nm).", tag='blue')
        if symmetrized_half_bilayer:
            logger(
                "Warning: 'Symmetrized half-bilayer (x2 resistance)' is enabled, but window coordinates already span "
                f"both leaflets (Z in [{domain_z_min:.2f}, {domain_z_max:.2f}] nm). Applying 2x resistance multiplier as requested.",
                tag='orange',
                bold=True,
            )
    elif domain_type in ('half_bilayer_positive', 'half_bilayer_negative'):
        leaflet_desc = 'z >= 0' if domain_type == 'half_bilayer_positive' else 'z <= 0'
        logger(
            f"Detected integration domain: single leaflet ({leaflet_desc}; Z in [{domain_z_min:.2f}, {domain_z_max:.2f}] nm).",
            tag='blue',
        )
        if symmetrized_half_bilayer:
            logger("Symmetrized half-bilayer enabled: multiplying integrated resistance by 2.0.", tag='green', bold=True)
        else:
            logger(
                f"Warning: Window coordinates span a single leaflet ({leaflet_desc}; Z in [{domain_z_min:.2f}, {domain_z_max:.2f}] nm) "
                "while 'Symmetrized half-bilayer: multiply resistance by 2' is unchecked. "
                "Integrating one leaflet without multiplying resistance by 2 will overestimate Peff by ~2x.",
                tag='orange',
                bold=True,
            )

    # Compute Resistivity and Peff if PMF available
    peff = None
    peff_corrected = None
    neutral_D_fallback = False  # True if charged-form D(z) had to be used for the neutral form
    log_peff = None
    log_peff_corrected = None
    log_bb = None
    log_bb_corrected = None
    diagnostics_report = {}
    try:
        if 'G_kJ_mol' in summary_df.columns:
            KBT = KB * T
            summary_df['Resistivity'] = np.exp(summary_df['G_kJ_mol'] / KBT) / summary_df['D_nm2_ps'].astype(float)
            
            # Calculate and display simulation summary statistics
            if file_tau_estimates:
                tZ_local_mean = float(np.mean(file_tau_estimates))
                n_tz = len(file_tau_estimates)
                tZ_error = float(np.std(file_tau_estimates, ddof=1) / np.sqrt(n_tz)) if n_tz > 1 else 0.0
                logger(f"\n--- SIMULATION SUMMARY (for dominant species of {compound_display})---", tag='blue', bold=True)
                logger(f"Global Correlation Time (tZ): {tZ_local_mean:.4f} ± {tZ_error:.4f} ps", tag='red')
                logger(f"(In research standards, it is recommended to ensure your total simulation length is at least 10 to 50 times tZ for the result to be statistically significant.)", tag='blue')
                logger(f"\n--- Windows with FASTEST diffusion (Shortest tZ, should be in water) ---", tag='red')
                fastest_windows = summary_df.sort_values(by='tau_ps').head(5)[['Z_pos_nm', 'tau_ps', 'R2']]
                for _, row in fastest_windows.iterrows():
                    r2_disp = f"{row['R2']:.2f}" if pd.notna(row['R2']) else "N/A"
                    logger(f"  Z={row['Z_pos_nm']:.2f} nm, tau={row['tau_ps']:.2f} ps, R2={r2_disp}", tag='blue')
                logger(f"\n--- Windows with SLOWEST diffusion (Longest tZ, should be in membrane) ---", tag='red')
                slowest_windows = summary_df.sort_values(by='tau_ps', ascending=False).head(5)[['Z_pos_nm', 'tau_ps', 'R2']]
                for _, row in slowest_windows.iterrows():
                    r2_disp = f"{row['R2']:.2f}" if pd.notna(row['R2']) else "N/A"
                    logger(f"  Z={row['Z_pos_nm']:.2f} nm, tau={row['tau_ps']:.2f} ps, R2={r2_disp}", tag='blue')
                logger(f"\nSimulation time step: {time_step_of_simulation:g} ps", tag='blue')
                logger(f"Interval size used: {interval_size_points} points (~{interval_size_points * time_step_of_simulation:.1f} ps)", tag='blue')
                logger(f"Total simulation time: {max_simulation_time_ps / 1000:.2f} ns\n", tag='blue')
            
            z_D_min = float(summary_df['Z_pos_nm'].min())
            z_D_max = float(summary_df['Z_pos_nm'].max())
            try:
                D_primary_interp = build_clamped_D_interpolator(summary_df['Z_pos_nm'], summary_df['D_nm2_ps'])
            except ValueError:
                D_primary_interp = None

            z_lo = max(z_D_min, pmf_z_min)
            z_hi = min(z_D_max, pmf_z_max)
            if pmf_interp is None or D_primary_interp is None or not (np.isfinite(z_lo) and np.isfinite(z_hi) and z_hi > z_lo):
                logger(
                    f"Error: Cannot integrate resistivity — PMF Z range [{pmf_z_min:.2f}, {pmf_z_max:.2f}] nm "
                    f"and umbrella window Z range [{z_D_min:.2f}, {z_D_max:.2f}] nm do not overlap (or D(z) has no positive values).",
                    tag='red',
                    bold=True,
                )
                total_resistance = np.nan
            else:
                if z_lo > z_D_min + 1e-3 or z_hi < z_D_max - 1e-3:
                    logger(
                        f"Warning: Integration domain restricted to overlap [{z_lo:.2f}, {z_hi:.2f}] nm "
                        f"(umbrella windows: [{z_D_min:.2f}, {z_D_max:.2f}] nm; PMF: [{pmf_z_min:.2f}, {pmf_z_max:.2f}] nm).",
                        tag='orange',
                        bold=True,
                    )
                z_grid = build_integration_grid(z_lo, z_hi)
                g_grid = pmf_interp(z_grid)
                d_grid = D_primary_interp(z_grid)
                # Log-space shifted integration avoids exp(G/kBT) float64 overflow on high barriers
                with np.errstate(over='ignore', divide='ignore', invalid='ignore'):
                    log_r_grid = g_grid / KBT - np.log(d_grid)
                    log_shift = float(np.max(log_r_grid))
                    if not np.isfinite(log_shift):
                        total_resistance = np.nan
                    else:
                        scaled_int = float(simpson(np.exp(log_r_grid - log_shift), x=z_grid)) * resistance_multiplier
                        total_resistance = float(np.exp(log_shift + np.log(scaled_int))) if scaled_int > 0 else np.nan
                dz_used = (z_hi - z_lo) / (len(z_grid) - 1)
                logger(f"Integrated resistivity on dense grid ({len(z_grid)} pts, Z in [{z_lo:.2f}, {z_hi:.2f}] nm, dz={dz_used:.4f} nm).", tag='blue')
            with np.errstate(divide='ignore', invalid='ignore'):
                peff = (1.0 / total_resistance) if total_resistance != 0 else np.nan
                peff_cm_s = peff * 1e-7 * 1e12
            peff_valid = bool(np.isfinite(peff_cm_s) and peff_cm_s > 0)
            if not peff_valid:
                logger(f"Permeability (Peff): {peff:.2e} nm/ps ({peff_cm_s:.2e} cm/s)", tag='red')
                logger(f"Total Resistance: {total_resistance:.2e}", tag='red')
                logger("")
                if not np.isfinite(peff_cm_s):
                    logger('Invalid Peff detected (non-finite). Check PMF and D(z) inputs.', tag='red')
                elif peff_cm_s < 0:
                    logger('Warning: Peff is negative. This indicates problematic PMF normalization or D(z) values.', tag='red')
                else:
                    logger('Invalid Peff detected (<=0). Check PMF and D(z) inputs.', tag='red')
                log_peff = None
                log_bb = None
            else:
                log_peff = float(np.log10(peff_cm_s))
                log_bb = (log_peff - regression_intercept) / regression_slope

            # Always execute convergence diagnostics on both valid and invalid runs (G3.1)
            dominant_label = 'ionized' if is_dual_form else 'dominant'
            diagnostics_report['dominant'] = run_convergence_diagnostics(
                summary_df,
                species_label=dominant_label,
                d_col='D_nm2_ps',
                r_col='Resistivity',
                g_col='G_kJ_mol',
                tau_col='tau_ps',
                r2_col='R2',
                est_col='Estimates',
                interval_size_points=interval_size_points,
                dt_ps=time_step_of_simulation,
                max_simulation_time_ps=max_simulation_time_ps,
                bulk_z_cutoff=bulk_z_cutoff,
                domain_type=domain_type,
                peff_valid=peff_valid,
                use_optimized_interval=use_optimized_interval,
                logger=logger,
            )
            
            # Apply pKa correction if pKa is provided AND at least one of acid/base is selected
            if pka_correction_possible:
                if peff_valid:
                    logger(f"Permeability (Peff) - Ionized form only: {peff:.2e} nm/ps ({peff_cm_s:.2e} cm/s)", tag='red')
                    logger(f"LogPeff (ionized form only): {log_peff:.4f}", tag='red')
                    logger("")
                    logger(f"LogBB (ionized form only): {log_bb:.4f}", tag='logbb_highlight')
                    logger("")
                else:
                    logger('Skipping ionized LogPeff/LogBB reporting due to invalid Peff.', tag='red')
                try:
                    # Dual-species permeability at configured pH (bulk-concentration referenced):
                    # 1. Reference both PMFs to total bulk drug concentration:
                    #    G_c*(z) = G_c(z) - kBT * ln(f_c),  G_n*(z) = G_n(z) - kBT * ln(f_n)
                    # 2. Compute R_c*(z) = exp(G_c*(z)/kBT) / D_c(z) and R_n*(z) = exp(G_n*(z)/kBT) / D_n(z)
                    # 3. Combine parallel pathways in conductance form: R(z) = 1 / (1/R_c*(z) + 1/R_n*(z))
                    # 4. Integrate R(z) to get total resistance

                    pKa_val = float(pKa)
                    pH_val = float(pH)
                    KBT = KB * T
                    ln10 = np.log(10.0)

                    # Log-space Henderson-Hasselbalch fractions avoid 10**(pH - pKa) overflow/underflow
                    if is_acid:
                        ln_f_n = -float(np.logaddexp(0.0, (pH_val - pKa_val) * ln10))
                        ln_f_c = -float(np.logaddexp(0.0, (pKa_val - pH_val) * ln10))
                        logger(f"pKa bulk-concentration referencing (acid) | pKa={pKa_val:.2f}, pH={pH_val:g}", tag='blue')
                    elif is_base:
                        ln_f_n = -float(np.logaddexp(0.0, (pKa_val - pH_val) * ln10))
                        ln_f_c = -float(np.logaddexp(0.0, (pH_val - pKa_val) * ln10))
                        logger(f"pKa bulk-concentration referencing (base) | pKa={pKa_val:.2f}, pH={pH_val:g}", tag='blue')

                    shift_neutral = -KBT * ln_f_n
                    shift_charged = -KBT * ln_f_c
                    fraction_neutral = float(np.exp(ln_f_n))
                    fraction_charged = float(np.exp(ln_f_c))
                    logger(f"Fraction neutral at pH {pH_val:g}: {fraction_neutral:.4f} (bulk PMF shift = +{shift_neutral:.4f} kJ/mol)", tag='blue')
                    logger(f"Fraction ionized at pH {pH_val:g}: {fraction_charged:.4f} (bulk PMF shift = +{shift_charged:.4f} kJ/mol)", tag='blue')

                    # Load neutral species PMF
                    logger("")
                    logger(f"\n--- Processing neutral {compound_display} species PMF and umbrella files for pKa correction ---", tag='blue', bold=True)
                    logger("")
                    logger(f"Processing neutral PMF:", tag='blue')
                    logger(f"{pmf_neutral_path}", tag='orange')
                    logger("")
                    z_neu_raw, g_neu_raw = read_xvg_columns(pmf_neutral_path)
                    if len(z_neu_raw) < 2:
                        raise ValueError(f"Neutral PMF file '{pmf_neutral_path}' contains insufficient valid data points.")
                    g_neu_kj, _ = convert_pmf_to_kj_mol(
                        g_neu_raw, pmf_neutral_path, T, unit_override=pmf_energy_unit, logger=logger, label='Neutral PMF'
                    )
                    g_neu_kj, _ = normalize_pmf_to_bulk(
                        z_neu_raw, g_neu_kj, bulk_z_cutoff=bulk_z_cutoff, label='Neutral PMF', logger=logger, tag='blue'
                    )
                    z_neu_u, g_neu_u = deduplicate_xy_sorted(z_neu_raw, g_neu_kj)
                    if len(z_neu_u) < 2:
                        raise ValueError(f"Neutral PMF file '{pmf_neutral_path}' contains insufficient unique Z coordinates.")
                    logger("")
                    pmf_neutral_df = pd.DataFrame({'Z_pos': z_neu_u, 'G_kJ_mol': g_neu_u})

                    # Apply bulk-concentration reference shift to neutral PMF: G_n*(z) = G_n(z) - kBT * ln(f_n)
                    pmf_neutral_df['G_kJ_mol_offset'] = pmf_neutral_df['G_kJ_mol'] + shift_neutral

                    pmf_neutral_interp, pmf_neu_z_min, pmf_neu_z_max = build_clamped_pmf_interpolator(
                        pmf_neutral_df['Z_pos'], pmf_neutral_df['G_kJ_mol_offset']
                    )
                    z_win_arr_n = summary_df['Z_pos_nm'].to_numpy(dtype=float)
                    n_out_neu = int(np.sum((z_win_arr_n < pmf_neu_z_min - 1e-6) | (z_win_arr_n > pmf_neu_z_max + 1e-6)))
                    if n_out_neu > 0:
                        logger(
                            f"Warning: {n_out_neu} umbrella window(s) lie outside the neutral PMF Z range "
                            f"[{pmf_neu_z_min:.2f}, {pmf_neu_z_max:.2f}] nm. Neutral PMF values are clamped (no extrapolation) "
                            f"and combined integration is restricted to the overlapping Z domain.",
                            tag='orange',
                            bold=True,
                        )
                    summary_df['G_kJ_mol_neutral_offset'] = pmf_neutral_interp(summary_df['Z_pos_nm'])

                    # --- Calculate D(z) for neutral species from umbrella sampling files ---
                    # Prefer the function argument 'neutral_folder' if provided; otherwise fallback to folder/neutral
                    neutral_src = neutral_folder if (neutral_folder and os.path.isdir(neutral_folder)) else os.path.join(folder, 'neutral')
                    neutral_files = []
                    if os.path.isdir(neutral_src):
                        logger(f"Looking for pullx/umbrella .xvg files in neutral folder:", tag='blue')
                        logger(f"{neutral_src}", tag='orange')
                        # Only process umbrella sampling trajectory files (e.g., *pullx.xvg); skip PMF .xvg
                        neutral_files = [
                            os.path.join(neutral_src, f)
                            for f in os.listdir(neutral_src)
                            if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())
                        ]
                    if max_files and neutral_files:
                        neutral_files = neutral_files[:max_files]
                    df_neutral_D = None
                    max_neutral_simulation_time_ps = 0.0
                    neutral_dt_median = time_step_of_simulation
                    if not neutral_files:
                        neutral_D_fallback = True
                        _warn_neutral_D_fallback(logger, f"no neutral umbrella (pullx) .xvg files found in '{neutral_src}'")
                        logger('Check your folder structure', tag='red')
                        D_neutral_interp = build_clamped_D_interpolator(summary_df['Z_pos_nm'], summary_df['D_nm2_ps'])
                    else:
                        df_neutral_D, neu_meta = _process_umbrella_windows(
                            neutral_files,
                            interval_size_points,
                            ref_dt=None,
                            compare_dt=time_step_of_simulation,
                            species_label='neutral',
                            col_suffix='_neutral',
                            log_full_path=True,
                            stop_event=stop_event,
                            logger=logger,
                            pool_holder=pool_arg,
                        )
                        if neu_meta['stopped']:
                            _shutdown_pool(shared_pool)
                            logger('Stop requested. Exiting neutral loop.', tag='blue')
                            return None
                        if neu_meta['median_dt']:
                            neutral_dt_median = neu_meta['median_dt']
                        max_neutral_simulation_time_ps = neu_meta['max_time_ps']
                        if df_neutral_D is not None and not df_neutral_D.empty:
                            df_neutral_D['G_kJ_mol_neutral_offset'] = pmf_neutral_interp(df_neutral_D['Z_pos_nm'])
                            with np.errstate(over='ignore', divide='ignore'):
                                df_neutral_D['Resistivity_neutral'] = (
                                    np.exp(df_neutral_D['G_kJ_mol_neutral_offset'] / KBT)
                                    / df_neutral_D['D_nm2_ps_neutral']
                                )
                            neutral_plot_df = df_neutral_D.copy()
                            D_neutral_interp = build_clamped_D_interpolator(df_neutral_D['Z_pos_nm'], df_neutral_D['D_nm2_ps_neutral'])
                        else:
                            neutral_D_fallback = True
                            _warn_neutral_D_fallback(logger, 'no valid D(z) estimates could be obtained from the neutral umbrella files')
                            D_neutral_interp = build_clamped_D_interpolator(summary_df['Z_pos_nm'], summary_df['D_nm2_ps'])

                    _shutdown_pool(shared_pool)
                    # Calculate bulk-referenced R_charged(z) and R_neutral(z)
                    summary_df['G_kJ_mol_charged_offset'] = summary_df['G_kJ_mol'] + shift_charged
                    summary_df['D_nm2_ps_neutral'] = np.maximum(
                        np.asarray(D_neutral_interp(summary_df['Z_pos_nm']), dtype=float),
                        float(np.finfo(float).tiny),
                    )
                    with np.errstate(over='ignore', divide='ignore', invalid='ignore'):
                        log_rc_win = summary_df['G_kJ_mol'] / KBT - np.log(summary_df['D_nm2_ps'].astype(float)) - ln_f_c
                        log_rn_win = summary_df['G_kJ_mol_neutral_offset'] / KBT - np.log(summary_df['D_nm2_ps_neutral'])
                        summary_df['Resistivity_charged'] = np.exp(log_rc_win)
                        summary_df['Resistivity_neutral'] = np.exp(log_rn_win)
                        summary_df['Resistivity_combined'] = np.exp(-np.logaddexp(-log_rc_win, -log_rn_win))

                    logger("")
                    logger(f"Using combined resistivity formula - calculating neutral species D(z) from the neutral simulation umbrella files and PMF", tag='blue')
                    logger("")
                    # Calculate corrected permeability by integrating combined resistivity on a dense grid over the PMF/window overlap
                    z_comb_lo = max(z_D_min, pmf_z_min, pmf_neu_z_min)
                    z_comb_hi = min(z_D_max, pmf_z_max, pmf_neu_z_max)
                    if df_neutral_D is not None and not df_neutral_D.empty:
                        z_Dn_min = float(df_neutral_D['Z_pos_nm'].min())
                        z_Dn_max = float(df_neutral_D['Z_pos_nm'].max())
                        if z_Dn_min > z_comb_lo + 0.05 or z_Dn_max < z_comb_hi - 0.05:
                            logger(
                                f"Warning: Neutral D(z) windows [{z_Dn_min:.2f}, {z_Dn_max:.2f}] nm are narrower than the integration domain "
                                f"[{z_comb_lo:.2f}, {z_comb_hi:.2f}] nm; D_n(z) is clamped to its boundary values outside its window range.",
                                tag='orange',
                            )
                    if D_primary_interp is None or not (np.isfinite(z_comb_lo) and np.isfinite(z_comb_hi) and z_comb_hi > z_comb_lo):
                        logger(
                            f"Error: Cannot integrate combined resistivity — ionized PMF [{pmf_z_min:.2f}, {pmf_z_max:.2f}] nm, "
                            f"neutral PMF [{pmf_neu_z_min:.2f}, {pmf_neu_z_max:.2f}] nm, and umbrella windows [{z_D_min:.2f}, {z_D_max:.2f}] nm "
                            f"do not overlap (or D(z) has no positive values).",
                            tag='red',
                            bold=True,
                        )
                        total_resistance_corrected = np.nan
                    else:
                        if z_comb_lo > z_D_min + 1e-3 or z_comb_hi < z_D_max - 1e-3:
                            logger(
                                f"Warning: Combined integration domain restricted to overlap [{z_comb_lo:.2f}, {z_comb_hi:.2f}] nm "
                                f"(windows: [{z_D_min:.2f}, {z_D_max:.2f}] nm; ionized PMF: [{pmf_z_min:.2f}, {pmf_z_max:.2f}] nm; "
                                f"neutral PMF: [{pmf_neu_z_min:.2f}, {pmf_neu_z_max:.2f}] nm).",
                                tag='orange',
                                bold=True,
                            )
                        z_grid_c = build_integration_grid(z_comb_lo, z_comb_hi)
                        g_c_grid = pmf_interp(z_grid_c) + shift_charged
                        g_n_grid = pmf_neutral_interp(z_grid_c)
                        d_c_grid = D_primary_interp(z_grid_c)
                        d_n_grid = np.maximum(
                            np.asarray(D_neutral_interp(z_grid_c), dtype=float),
                            float(np.finfo(float).tiny),
                        )
                        # Log-space conductance combination and shifted integration prevent overflow/underflow
                        with np.errstate(over='ignore', divide='ignore', invalid='ignore'):
                            log_rc_grid = g_c_grid / KBT - np.log(d_c_grid)
                            log_rn_grid = g_n_grid / KBT - np.log(d_n_grid)
                            log_rcomb_grid = -np.logaddexp(-log_rc_grid, -log_rn_grid)
                            log_shift_c = float(np.max(log_rcomb_grid))
                            if not np.isfinite(log_shift_c):
                                total_resistance_corrected = np.nan
                            else:
                                scaled_int_c = float(simpson(np.exp(log_rcomb_grid - log_shift_c), x=z_grid_c)) * resistance_multiplier
                                total_resistance_corrected = float(np.exp(log_shift_c + np.log(scaled_int_c))) if scaled_int_c > 0 else np.nan
                        dz_c = (z_comb_hi - z_comb_lo) / (len(z_grid_c) - 1)
                        logger(f"Integrated combined resistivity on dense grid ({len(z_grid_c)} pts, Z in [{z_comb_lo:.2f}, {z_comb_hi:.2f}] nm, dz={dz_c:.4f} nm).", tag='blue')
                    with np.errstate(divide='ignore', invalid='ignore'):
                        peff_corrected = (1.0 / total_resistance_corrected) if total_resistance_corrected != 0 else np.nan
                        peff_corrected_cm_s = peff_corrected * 1e-7 * 1e12
                    peff_corrected_valid = bool(np.isfinite(peff_corrected_cm_s) and peff_corrected_cm_s > 0)

                    # Run shared convergence diagnostics on neutral windows (G3.3)
                    if df_neutral_D is not None and not df_neutral_D.empty:
                        neutral_domain_type, _, _ = detect_bilayer_domain(df_neutral_D['Z_pos_nm'].values)
                        diagnostics_report['neutral'] = run_convergence_diagnostics(
                            df_neutral_D,
                            species_label='neutral',
                            d_col='D_nm2_ps_neutral',
                            r_col='Resistivity_neutral',
                            g_col='G_kJ_mol_neutral_offset',
                            tau_col='tau_ps_neutral',
                            r2_col='R2_neutral',
                            est_col='Estimates_neutral',
                            interval_size_points=interval_size_points,
                            dt_ps=neutral_dt_median,
                            max_simulation_time_ps=max_neutral_simulation_time_ps,
                            bulk_z_cutoff=bulk_z_cutoff,
                            domain_type=neutral_domain_type,
                            peff_valid=peff_corrected_valid,
                            use_optimized_interval=use_optimized_interval,
                            logger=logger,
                        )

                    species_type = "Acid" if is_acid else "Base"
                    logger(f"Compound type: {species_type}", tag='blue')
                    logger("")
                    if peff_corrected_valid:
                        log_peff_corrected = float(np.log10(peff_corrected_cm_s))
                        log_bb_corrected = (log_peff_corrected - regression_intercept) / regression_slope
                        logger(f"Corrected Peff (accounting for ionized and neutral species): {peff_corrected:.2e} nm/ps ({peff_corrected_cm_s:.2e} cm/s)", tag='red')
                        logger(f"Corrected LogPeff: {log_peff_corrected:.4f}", bold=True, tag='red')
                        logger("")
                        logger(f"-----------------------------------------------------------", tag='red')
                        logger(f"|           LogBB (corrected): {log_bb_corrected:.4f}       |", tag='logbb_highlight')
                        logger("-----------------------------------------------------------", tag='red')
                        if neutral_D_fallback:
                            logger(
                                "WARNING: the corrected Peff/LogBB above were computed with the CHARGED-form D(z) "
                                "substituted for the neutral form (no neutral D(z) available). Treat as approximate.",
                                tag='orange',
                                bold=True,
                            )
                    else:
                        log_peff_corrected = None
                        log_bb_corrected = None
                        logger(f"Invalid corrected Peff detected ({peff_corrected:.2e} nm/ps, {peff_corrected_cm_s:.2e} cm/s; Total Resistance: {total_resistance_corrected:.2e}).", tag='red')
                        logger("Skipping corrected LogPeff/LogBB calculation because corrected Peff is non-finite or <= 0.", tag='red')

                    # Add dedicated graphs for neutral species when acid/base correction is applied
                    try:
                        fig_neutral_d = Figure(figsize=(3.5, 2.5))
                        ax_nd = fig_neutral_d.add_subplot(111)
                        if neutral_plot_df is not None:
                            x_vals = neutral_plot_df['Z_pos_nm'].values
                            y_vals = neutral_plot_df['D_nm2_ps_neutral'].values
                            y_err = neutral_plot_df['Std_Error_neutral'].values if 'Std_Error_neutral' in neutral_plot_df.columns else None
                        else:
                            x_vals = summary_df['Z_pos_nm'].values
                            y_vals = summary_df['D_nm2_ps_neutral'].values
                            y_err = None
                        ax_nd.errorbar(x_vals, y_vals, yerr=y_err, fmt='-o', color='#27AE60', ecolor='#27AE60', capsize=3, linewidth=2)
                        if neutral_D_fallback:
                            ax_nd.set_title('Neutral form D(z): charged D(z) used as fallback', fontsize=9, color='#C0392B')
                        else:
                            ax_nd.set_title('Local diffusion coefficient of neutral form', fontsize=9)
                        ax_nd.set_xlabel('Z-position (nm)', fontsize=8)
                        ax_nd.set_ylabel('D (nm^2/ps)', fontsize=8)
                        ax_nd.tick_params(labelsize=7)
                        ax_nd.grid(True, linestyle='--', alpha=0.5)
                        fig_neutral_d.tight_layout(pad=0.5)
                        figs.append(fig_neutral_d)
                        graph_names.append('Neutral_D_profile')
                    except Exception as e:
                        logger(f"Failed to plot neutral D(z): {e}", tag='red')

                    try:
                        fig_neutral_pmf = Figure(figsize=(3.5, 2.5))
                        ax_np = fig_neutral_pmf.add_subplot(111)
                        ax_np.plot(pmf_neutral_df['Z_pos'], pmf_neutral_df['G_kJ_mol'], label=r'Neutral PMF ($G_n$)', color='#27AE60', linewidth=2)
                        ax_np.plot(pmf_neutral_df['Z_pos'], pmf_neutral_df['G_kJ_mol_offset'], label=r'Bulk-referenced neutral PMF ($G_n - k_B T \ln f_n$)', color='#C0392B', linestyle='--', linewidth=1.5)
                        ax_np.set_title('Potential of mean force of neutral form', fontsize=9)
                        ax_np.set_xlabel('Z-position (nm)', fontsize=8)
                        ax_np.set_ylabel('Free Energy G (kJ/mol)', fontsize=8)
                        ax_np.tick_params(labelsize=7)
                        ax_np.axhline(y=0, color='red', linestyle=':', linewidth=1.2)
                        ax_np.grid(True, linestyle='--', alpha=0.5)
                        ax_np.legend(fontsize=7)
                        fig_neutral_pmf.tight_layout(pad=0.5)
                        figs.append(fig_neutral_pmf)
                        graph_names.append('Neutral_PMF')
                    except Exception as e:
                        logger(f"Failed to plot neutral PMF: {e}", tag='red')
                except Exception as pka_err:
                    _shutdown_pool(shared_pool)
                    logger(f"pKa correction failed: {pka_err}")
            else:
                # No pKa correction applied: annotate as ionized-only if acid/base was requested but inputs were missing
                if peff_valid:
                    logger(f"LogPeff: {log_peff:.4f}", tag='red', bold=True)
                    logger("")
                    logger(f"--------------------------------------------", tag='red')
                    logger(f"|          LogBB: {log_bb:.4f}         |", tag='logbb_highlight')
                    logger(f"--------------------------------------------", tag='red')
                    if pka_correction_requested:
                        logger(
                            "NOTE: LogPeff/LogBB above refer to the IONIZED form only (pKa correction not applied).",
                            tag='orange',
                            bold=True,
                        )
                    logger("")
                    logger("")
                    logger("")
                    logger('--------------------------------------------------------------------', tag='green')
                    logger(f'LogBB calculation finished successfully for {compound_display}', tag='green')
                    logger('--------------------------------------------------------------------', tag='green')
                else:
                    logger('LogPeff/LogBB not reported due to invalid Peff.', tag='red')
    except Exception as e:
        logger(f"Failed to compute Peff/logBB: {e}")

    _shutdown_pool(shared_pool)
    return {'summary_df': summary_df, 'pmf_df': pmf_df, 'figs': figs, 'graph_names': graph_names,
            'peff': peff, 'peff_corrected': peff_corrected,
            'log_peff': log_peff, 'log_peff_corrected': log_peff_corrected,
            'logbb': log_bb, 'logbb_corrected': log_bb_corrected,
            'timestep': time_step_of_simulation, 'total_time_ns': max_simulation_time_ps / 1000 if max_simulation_time_ps else 0,
            'domain_type': domain_type, 'resistance_multiplier': resistance_multiplier,
            'diagnostics': diagnostics_report, 'neutral_D_fallback': neutral_D_fallback}
            

# Smoke test handler (use existing umbrella files; no demo data required)
if __name__ == '__main__' and args.smoke_test:
    print('Running SMOKE TEST using the folder selected in script (if any) or environment...')
    folder_test = globals().get('file_folder') or os.environ.get('BBB_FOLDER') or os.getcwd()
    print(f'Using folder for smoke test: {folder_test}')
    Tval = float(os.environ.get('BBB_TEMP', '310'))
    pmf_env = os.environ.get('BBB_PMF') or None
    pmf_neutral_env = os.environ.get('BBB_PMF_NEUTRAL') or None
    neutral_folder_env = os.environ.get('BBB_NEUTRAL_FOLDER') or None
    ionized_folder_env = os.environ.get('BBB_IONIZED_FOLDER') or None
    pka_env = os.environ.get('BBB_PKA') or None
    is_base_env = os.environ.get('BBB_IS_BASE', '0').lower() in ('1', 'true', 'yes')
    is_acid_default = '0' if is_base_env else '1'
    is_acid_env = os.environ.get('BBB_IS_ACID', is_acid_default).lower() in ('1', 'true', 'yes')
    interval_env = int(os.environ.get('BBB_INTERVAL', str(DEFAULT_INTERVAL_POINTS)))
    pmf_unit_env = os.environ.get('BBB_PMF_UNIT', 'Auto')
    bulk_z_env = float(os.environ.get('BBB_BULK_Z', '3.5'))
    half_bilayer_env = os.environ.get('BBB_HALF_BILAYER', '0').lower() in ('1', 'true', 'yes')
    ph_env = float(os.environ.get('BBB_PH', str(DEFAULT_PH)))
    max_files_raw = os.environ.get('BBB_MAX_FILES', '2').strip()
    max_files_env = int(max_files_raw) if max_files_raw and int(max_files_raw) > 0 else None

    if not ionized_folder_env and pka_env and (is_acid_env or is_base_env):
        cand_ion = os.path.join(folder_test, 'ionized')
        if os.path.isdir(cand_ion):
            ionized_folder_env = cand_ion
    if not neutral_folder_env:
        cand_neu = os.path.join(folder_test, 'neutral')
        if os.path.isdir(cand_neu):
            neutral_folder_env = cand_neu

    res = run_simulation(
        folder_test,
        Tval,
        pmf_path=pmf_env,
        pmf_neutral_path=pmf_neutral_env,
        pKa=pka_env,
        is_acid=is_acid_env if (pka_env is not None) else False,
        is_base=is_base_env if (pka_env is not None) else False,
        monitor=False,
        logger=_console_logger,
        stop_event=None,
        max_files=max_files_env,
        ionized_folder=ionized_folder_env,
        neutral_folder=neutral_folder_env,
        interval_size_points=interval_env,
        pmf_energy_unit=pmf_unit_env,
        bulk_z_cutoff=bulk_z_env,
        symmetrized_half_bilayer=half_bilayer_env,
        pH=ph_env,
    )
    dual_requested = bool(pka_env and (is_acid_env or is_base_env) and pmf_neutral_env)
    ok = bool(res and 'summary_df' in res and not res['summary_df'].empty)
    if ok and dual_requested:
        ok = bool(res.get('peff_corrected') is not None and np.isfinite(res['peff_corrected']) and res['peff_corrected'] > 0)
    if ok:
        print('SMOKE TEST PASSED: simulation produced results.')
        sys.exit(0)
    else:
        print('SMOKE TEST FAILED: no results produced or errors occurred.')
        sys.exit(2)

# If the user runs the script normally, show the Run window
def start_run_window():
    _ensure_gui_imports()
    root_run = tk.Tk()
    root_run.title('MD3B - Blood Brain Barrier permeability from MD umbrella sampling simulations')
    root_run.resizable(True, True)
    screen_width = root_run.winfo_screenwidth()
    screen_height = root_run.winfo_screenheight()
    init_width = min(1560, max(960, screen_width - 40))
    init_height = min(860, max(550, screen_height - 70))
    pos_x = max(0, (screen_width - init_width) // 2)
    pos_y = max(0, (screen_height - init_height) // 2)
    root_run.geometry(f"{init_width}x{init_height}+{pos_x}+{pos_y}")
    root_run.configure(bg='#f0f0f0')
    
    # Create menu bar
    menubar = tk.Menu(root_run)
    root_run.config(menu=menubar)
    
    # Help menu
    help_menu = tk.Menu(menubar, tearoff=0)
    menubar.add_cascade(label='Using the interface', menu=help_menu)
    
    # About menu (separate)
    about_menu = tk.Menu(menubar, tearoff=0)
    menubar.add_cascade(label='About', menu=about_menu)

    def create_responsive_text_dialog(title, content, width=600, height=420, font_size=10, bold_first_line=False):
        dlg = tk.Toplevel(root_run)
        dlg.title(title)
        dlg.configure(bg='white')
        dlg.resizable(True, True)
        dlg.minsize(240, 80)
        sw = dlg.winfo_screenwidth()
        sh = dlg.winfo_screenheight()

        body_fnt = tkfont.Font(family='Segoe UI', size=font_size)
        title_fnt = tkfont.Font(family='Segoe UI', size=font_size + 2, weight='bold')
        line_space = body_fnt.metrics('linespace')

        cleaned_content = content.rstrip('\n')
        raw_lines = cleaned_content.split('\n')
        max_line_px = max(
            (title_fnt.measure(ln) if (idx == 0 and bold_first_line) else body_fnt.measure(ln))
            for idx, ln in enumerate(raw_lines)
        ) if raw_lines else 300

        max_allowed_w = min(max(width, 500), max(340, sw - 80))
        w = min(max_allowed_w, max(340, max_line_px + 54))

        pad_x, pad_y = 16, 12
        px = max(0, (sw - w) // 2)
        py = max(0, (sh - 400) // 2)
        dlg.geometry(f"{w}x400+{px}+{py}")
        dlg.grid_rowconfigure(0, weight=1)
        dlg.grid_columnconfigure(0, weight=1)
        dlg.grid_columnconfigure(1, weight=0)

        text_widget = tk.Text(
            dlg,
            wrap='word',
            width=1,
            height=1,
            font=body_fnt,
            bg='white',
            fg='#1f2c3d',
            relief='flat',
            bd=0,
            highlightthickness=0,
            padx=pad_x,
            pady=pad_y
        )
        v_scroll = ttk.Scrollbar(dlg, orient='vertical', command=text_widget.yview)
        _vscroll_visible = [False]

        def _on_yscroll(first, last):
            v_scroll.set(first, last)
            try:
                need_scroll = not (float(first) <= 0.001 and float(last) >= 0.999)
                if need_scroll != _vscroll_visible[0]:
                    _vscroll_visible[0] = need_scroll
                    if need_scroll:
                        v_scroll.grid(row=0, column=1, sticky='ns')
                    else:
                        v_scroll.grid_remove()
            except Exception:
                pass

        text_widget.configure(yscrollcommand=_on_yscroll)
        text_widget.grid(row=0, column=0, sticky='nsew')

        sizegrip = ttk.Sizegrip(dlg)
        sizegrip.place(relx=1.0, rely=1.0, anchor='se')

        text_widget.insert('1.0', cleaned_content)
        if bold_first_line:
            text_widget.tag_config('title', font=title_fnt)
            text_widget.tag_add('title', '1.0', '1.end')

        # Prevent ASCII folder trees and separator lines from wrapping into broken fragments on resize
        text_widget.tag_config('nowrap', wrap='none')
        for idx, ln in enumerate(raw_lines, start=1):
            stripped = ln.strip()
            if any(tok in ln for tok in ('├──', '└──', '└─', '│')) or (
                len(stripped) >= 10 and set(stripped) <= {'=', '-'}
            ):
                text_widget.tag_add('nowrap', f'{idx}.0', f'{idx}.end')

        text_widget.config(state='disabled')

        # Measure exact rendered pixel height and fit the dialog snugly to its content with zero scrollbar
        try:
            dlg.update_idletasks()
            _set_win32_class_bg(dlg, '#ffffff')
            _set_win32_class_bg(text_widget, '#ffffff')
            dlg.update()
            ypix = text_widget.count('1.0', 'end', 'ypixels')
            ypix_val = ypix[0] if isinstance(ypix, tuple) and ypix else (int(ypix) if ypix else 0)
            if ypix_val > 0:
                exact_h = min(max(70, ypix_val + 2 * pad_y + 6), sh - 80)
                py = max(0, (sh - exact_h) // 2)
                dlg.geometry(f"{w}x{exact_h}+{px}+{py}")
                dlg.update_idletasks()
                dlg.update()
                while text_widget.yview()[1] < 0.999 and exact_h < sh - 80:
                    exact_h = min(exact_h + line_space, sh - 80)
                    py = max(0, (sh - exact_h) // 2)
                    dlg.geometry(f"{w}x{exact_h}+{px}+{py}")
                    dlg.update_idletasks()
                    dlg.update()
        except Exception:
            pass

        def _on_dlg_mousewheel(event):
            try:
                if event.delta:
                    direction = -1 if event.delta > 0 else 1
                else:
                    direction = -1 if event.num == 4 else 1
                text_widget.yview_scroll(direction * 2, 'units')
            except Exception:
                pass

        text_widget.bind('<MouseWheel>', _on_dlg_mousewheel, add='+')
        text_widget.bind('<Button-4>', _on_dlg_mousewheel, add='+')
        text_widget.bind('<Button-5>', _on_dlg_mousewheel, add='+')
        return dlg

    def show_about():
        create_responsive_text_dialog(
            'About BBB Permeability Calculator',
            'Blood-Brain Barrier (BBB) Permeability Calculator\n\n'
            'MD3B v.1.01\n'
            '-------------------------------------------------\n\n'
            'This tool predicts Blood-Brain Barrier permeability from Molecular Dynamics simulations '
            'using the umbrella sampling biased technique.\n\n'
            'It processes local diffusion coefficient profiles D(z) and potentials of mean force (PMF) '
            'with overflow-safe log-space dense-grid integration and bulk-referenced dual-species '
            'acid/base correction to compute effective permeability (Peff, LogPeff) and LogBB.\n\n'
            'Permeability predictions help in drug development by assessing whether compounds can partition into the CNS.\n\n'
            'Developed at Pharmacy Department, National and Kapodistrian University of Athens, Greece.\n'
            'For feedback or technical issues please contact: vmyriant@pharm.uoa.gr\n\n'
            'Distributed under MIT License.\n\n'
            'Version 1.01\n'
            'Last updated: 12-2026',
            width=560,
            height=410,
            font_size=10,
            bold_first_line=True
        )

    def show_user_guide():
        separator_line = '=' * 50
        create_responsive_text_dialog(
            'User Guide',
            'USER GUIDE\n' +
            separator_line + '\n\n' +
            '1. PREPARING THE FOLDER STRUCTURE:\n'
            '   - Create a main folder (root folder) named after the compound under study (e.g., "[Drug name]")\n'
            '   - For ionizable acids or bases, create two case-sensitive subfolders: "neutral" and "ionized"\n'
            '   - For non-ionizable (single-species) compounds, place files in "neutral/" or directly in the root folder\n'
            '   - Place GROMACS umbrella sampling pullx/umbrella .xvg files and the PMF .xvg file in each folder:\n'
            '       a) "neutral/": neutral species trajectories and PMF\n'
            '       b) "ionized/": charged species trajectories and PMF (for dual-species correction)\n'
            '         NOTE: Comment lines starting with # or @ are skipped automatically via a fast C-level parser,\n'
            '               timestep (dt) is detected dynamically per trajectory from the Time column, and large\n'
            '               datasets (>25 MB on Windows) are processed in parallel across multiple CPU cores.\n\n'
            '2. CALCULATION SETTINGS:\n'
            '   - Click "Browse" to select the compound root folder\n'
            '   - Enter the MD simulation temperature in Kelvin (e.g., 310 K for body temperature or 323 K for DOPC)\n'
            '   - Interval size defaults to manual mode (50,000 points; Auto-optimize unchecked by default).\n'
            '     The textbox stays directly editable at all times: typing or clicking "Use recommended" /\n'
            '     "Use default" switches cleanly to manual mode without erasing a computed recommendation.\n'
            '     Check "Auto-optimize" (Fast or Thorough) to apply the target-blocks v3 sizing rule.\n'
            '   - PMF energy unit: defaults to "Auto" (inspects @ yaxis label / @ s0 legend for kJ, kcal/kCal, or kT;\n'
            '     defaults to kJ/mol matching gmx wham if unspecified). Override with "kJ/mol" or "kcal/mol" if needed.\n'
            '   - Bulk Z cutoff (nm): default 3.5 nm. Normalizes against |z| >= z_bulk for two-sided [-L, L] PMFs\n'
            '     or z >= z_bulk (z <= -z_bulk) for single-sided half-bilayer PMFs (0.1 nm tolerance around z=0),\n'
            '     and warns explicitly if no points lie in the bulk zone.\n'
            '   - Symmetrized half-bilayer: check "multiply resistance by 2" when your umbrella windows span only\n'
            '     a single leaflet ([0, L] or [-L, 0]) so Peff is not overestimated by 2x.\n'
            '   - Ionization, pKa & pH: select "Yes", choose Acid or Base, and enter pKa and pH (default 7.4, valid\n'
            '     [0, 14]) for dual bulk-referenced permeability; select "No (treat as single species)" for single-species.\n\n'
            '3. NUMERICS, DIAGNOSTICS & CONTROLS:\n'
            '   - PMFs and D(z) use boundary clamping (no extrapolation); resistivity is integrated on a dense uniform\n'
            '     grid (~0.005 nm) over the overlapping Z domain in overflow-safe log space.\n'
            '   - Click "Run calculation" to compute D(z), PMF, convergence diagnostics, LogPeff, and LogBB.\n'
            '   - Click "Stop calculation" to interrupt an active run (applies to both ionized and neutral loops).\n'
            '   - Click "End program" (or close the window) to stop active tasks and exit cleanly.\n\n'
            'ABOUT DUAL-SPECIES CORRECTION:\n'
            '   - Both ionized and neutral PMFs are referenced to total bulk drug concentration at the chosen pH:\n'
            '     G_c*(z) = G_c(z) - kBT*ln(f_c)  and  G_n*(z) = G_n(z) - kBT*ln(f_n)\n'
            '   - Pathway resistivities are combined in conductance form: R_combined(z) = 1 / (1/R_c*(z) + 1/R_n*(z))\n'
            '   - If no usable neutral umbrella trajectories are found, D_n(z) falls back to charged D_c(z) with a\n'
            '     prominent warning in the log, plot title, and popup dialog.\n',
            width=840,
            height=620,
            font_size=9,
            bold_first_line=True
        )

    def show_interval_help():
        separator_line = '=' * 50
        create_responsive_text_dialog(
            'Interval Size Guidance',
            'INTERVAL SIZE (BLOCK LENGTH) — target_blocks_v3\n' +
            separator_line + '\n\n'
            'The interval size controls how many trajectory points are grouped into each block\n'
            'when fitting the FFT position autocovariance C(t) = C(0)*exp(-t/tau) and computing D(z) = Var(z)/tau.\n'
            'Timestep (dt) is detected dynamically per trajectory from the .xvg Time column.\n\n'
            'Auto-optimize & Editable Manual Mode:\n'
            '  - Auto-optimize is unchecked by default (manual mode starts at 50,000 points).\n'
            '  - The interval textbox stays editable even when Auto-optimize is checked; typing, pasting,\n'
            '    or clicking "Use recommended" / "Use default" switches to manual mode without erasing\n'
            '    the computed recommendation.\n'
            '  - Clicking "Use recommended" while Auto-optimize is unchecked computes and fills the\n'
            '    recommendation on demand if a valid folder is selected.\n'
            '  - When Auto-optimize runs, it targets 10 blocks/window (floor: 1,000 points; no 15,000-pt cap),\n'
            '    preserving slow membrane-core windows and lengthening up to min_length // 5 if < 50x p90(tau_z).\n\n'
            'Manual mode warnings & tips:\n'
            '  - Each block should span >= 50x tau_z to avoid short-block D(z) overestimation bias.\n'
            '  - Aim for at least 5-10 blocks per window for reliable standard errors (ddof=1).\n'
            '  - Manual mode warns before running if the interval yields < 5 blocks/window or < 50x tau_z.\n',
            width=640,
            height=440,
            font_size=9,
            bold_first_line=True
        )

    def show_correction_summary():
        separator_line = '=' * 50
        create_responsive_text_dialog(
            'Dual-Species Bulk-Referenced Correction Summary',
            'DUAL-SPECIES BULK-REFERENCED CORRECTION SUMMARY\n' +
            separator_line + '\n\n'
            'When a compound exists in both ionized and neutral forms at a chosen pH (default 7.4),\n'
            'both pathways are referenced to total bulk drug concentration and combined in parallel:\n\n'
            '1) Exact log-space Henderson-Hasselbalch fractions (overflow-safe, no 1 - f_n cancellation):\n'
            '   - Acids (HA <-> H+ + A-):\n'
            '       f_n = 1 / (1 + 10^(pH - pKa)),   f_c = 1 / (1 + 10^(pKa - pH))\n'
            '   - Bases (B + H+ <-> BH+):\n'
            '       f_n = 1 / (1 + 10^(pKa - pH)),   f_c = 1 / (1 + 10^(pH - pKa))\n\n'
            '2) Bulk-concentration referencing of BOTH PMFs:\n'
            '   - G_c*(z) = G_c(z) - kBT * ln(f_c),   G_n*(z) = G_n(z) - kBT * ln(f_n)\n'
            '   - Under this referencing, G_n*(z) - G_c*(z) equals the MacCallum-Bennett-Tieleman\n'
            '     neutralization cost: (pKa - pH)*RT*ln(10) for bases, (pH - pKa)*RT*ln(10) for acids.\n'
            '   (Bulk normalization uses |z| >= bulk_z_cutoff for two-sided PMFs, or single-sided bulk\n'
            '    with a 0.1 nm tolerance around z = 0.)\n\n'
            '3) Boundary-clamped interpolation (no extrapolation) & fallback warnings:\n'
            '   - Both PMFs and D(z) profiles are clamped to their valid ranges (no cubic blowup outside\n'
            '     the PMF domain), and integration is restricted to the overlapping Z range.\n'
            '   - If neutral trajectories are unavailable, D_n(z) falls back to D_c(z) with explicit warnings.\n\n'
            '4) Log-space conductance combination & dense-grid integration:\n'
            '   - ln R_c*(z) = G_c*(z)/kBT - ln D_c(z),   ln R_n*(z) = G_n*(z)/kBT - ln D_n(z)\n'
            '   - R_combined(z) = exp(-logaddexp(-ln R_c*(z), -ln R_n*(z))) = 1 / (1/R_c*(z) + 1/R_n*(z))\n'
            '   - Integrated on a dense uniform grid (~0.005 nm) via shifted log-space Simpson rule\n'
            '     (multiplied by 2 if "Symmetrized half-bilayer" is enabled) to obtain Peff and LogBB.\n',
            width=680,
            height=540,
            font_size=9,
            bold_first_line=True
        )

    def show_faq():
        separator_line = '=' * 50
        create_responsive_text_dialog(
            'FAQ',
            'FREQUENTLY ASKED QUESTIONS\n' +
            separator_line + '\n\n' +
            'Q: What are umbrella sampling files and how is dt determined?\n'
            'A: GROMACS .xvg files containing (time, z) columns for each sampling window. Comment lines (#, @)\n'
            '   are skipped via a fast C-level parser, timestep (dt) is detected dynamically per file from the\n'
            '   Time column, and large multi-window datasets are processed in parallel across CPU cores.\n\n'
            'Q: What energy units are supported for PMF files?\n'
            'A: In "Auto" mode, MD3B parses @ yaxis label and @ s0 legend headers for kJ, kcal/kCal, or kT and\n'
            '   converts to kJ/mol (defaulting to kJ/mol when unspecified, matching gmx wham). You can also override\n'
            '   explicitly to kJ/mol or kcal/mol in Section 2.\n\n'
            'Q: How do Bulk Z cutoff, PMF clamping, dense integration, and Symmetrized half-bilayer work?\n'
            'A: Bulk Z cutoff (default 3.5 nm) defines bulk water: |z| >= cutoff for full [-L, L] bilayers or\n'
            '   z >= cutoff (z <= -cutoff) for single-sided profiles (0.1 nm tolerance around z = 0). PMFs are\n'
            '   clamped rather than extrapolated outside their Z range, and resistivity is integrated on a dense\n'
            '   ~0.005 nm grid over the overlapping Z domain. Enable "Symmetrized half-bilayer" for single-leaflet\n'
            '   data so Peff is not overestimated by 2x.\n\n'
            'Q: What does the red dashed curve on the Neutral PMF plot show?\n'
            'A: The solid green curve is G_n(z), referenced to pure neutral solute in bulk water (G = 0). The red\n'
            '   dashed curve is G_n*(z) = G_n(z) - kBT*ln(f_n), shifted upward by the free-energy cost of pulling\n'
            '   a molecule into the neutral protonation state relative to the total bulk drug concentration at the\n'
            '   selected pH. The horizontal red dotted line marks the bulk zero baseline (G = 0 kJ/mol).\n\n'
            'Q: What does LogBB mean and what is the BBB+/BBB- threshold?\n'
            'A: Following Carpenter et al. (Biophys. J. 107(3):630-641, 2014), the BBB+/BBB- classification\n'
            '   threshold is LogBB = 0.00 (corresponding to LogPeff = 0.00 in Carpenter et al.):\n'
            '     LogBB >= 0.00: BBB+ (brain-penetrant)\n'
            '     LogBB <  0.00: BBB- (limited / poor BBB penetration)\n\n'
            'Q: What does pKa correction do and can I change the pH?\n'
            'A: Yes — Section 3 lets you set both pKa and pH (default 7.4, valid [0, 14]). Both PMFs are referenced\n'
            '   to total bulk concentration and combined in overflow-safe log-space conductance form:\n'
            '   R_combined(z) = 1 / (1/R_c*(z) + 1/R_n*(z)). If neutral pullx files are missing, MD3B warns and\n'
            '   falls back to D_c(z). For reliable D(z), aim for >= 50x tau_z and 5-10 blocks per window.',
            width=720,
            height=620,
            font_size=9,
            bold_first_line=True
        )

    def show_contact():
        separator_line = '=' * 50
        create_responsive_text_dialog(
            'Contact & Support',
            'CONTACT & SUPPORT\n' +
            separator_line + '\n\n' +
            'For issues, questions, or suggestions please contact: vmyriant@pharm.uoa.gr\n\n'
            'Documentation:\n'
            '  See "Using the interface" -> User Guide, Dual-Species Correction Summary, and FAQ\n\n'
            'Troubleshooting:\n'
            '  - Ensure all input files are valid GROMACS .xvg files (time, z) or PMF (z, G)\n'
            '  - Check that folder paths ("neutral/" and "ionized/") and temperature (200-1000 K) are valid\n'
            '  - Review the Simulation Output panel for PMF/window overlap warnings, neutral D(z) fallback\n'
            '    notices, and convergence diagnostics\n\n'
            'File Format:\n'
            '  Input files should be GROMACS .xvg format with:\n'
            '  - Header lines starting with # or @\n'
            '  - Data columns: time, z-coordinate (or z-coordinate, free energy for PMFs)\n',
            width=560,
            height=380,
            font_size=10,
            bold_first_line=True
        )
    
    help_menu.add_command(label='User Guide', command=show_user_guide)
    help_menu.add_command(label='Interval Size Guidance', command=show_interval_help)
    help_menu.add_command(label='Neutral PMF correction', command=show_correction_summary)
    help_menu.add_command(label='FAQ', command=show_faq)
    help_menu.add_separator()
    help_menu.add_command(label='Contact & Support', command=show_contact)
    
    about_menu.add_command(label='About this Tool', command=show_about)
    
    # Configure grid weights for a resizable layout
    root_run.grid_rowconfigure(0, weight=1)  # Main content row
    root_run.grid_rowconfigure(1, weight=0)  # Status bar - fixed size
    root_run.grid_rowconfigure(2, weight=0)  # End button - fixed size
    root_run.grid_columnconfigure(0, weight=1)

    # Main horizontal PanedWindow allowing mouse-adjustable width between left controls and right results
    main_paned = tk.PanedWindow(
        root_run,
        orient='horizontal',
        sashwidth=8,
        sashpad=2,
        sashrelief='raised',
        showhandle=True,
        handlesize=10,
        sashcursor='sb_h_double_arrow',
        bg='#b8cae4',
        opaqueresize=True
    )
    main_paned.grid(row=0, column=0, sticky='nsew', padx=0, pady=0)
    
    # Color scheme
    primary_color = "#6DB9EE"
    success_color = "#7BA3ED"
    danger_color = "#D5564A"
    bg_color = '#eef3fb'
    frame_color = '#ffffff'
    label_color = '#1f2c3d'
    browse_color = "#135989"
    disabled_fg_color = "#F4ECEC"
    card_bg = '#f9fbff'
    card_border = '#dce6f5'
    section_title_font = ('Segoe UI', 12, 'bold')
    body_font = ('Segoe UI', 10)
    
    # Helper to create consistent card-like sections for inputs
    def create_section(parent, title, row, column, columnspan=1, sticky='nsew'):
        container = tk.Frame(parent, bg=frame_color)
        container.grid(row=row, column=column, columnspan=columnspan, sticky=sticky, padx=(10,6), pady=(2,5))
        title_label = tk.Label(container, text=title, font=section_title_font, bg=frame_color, fg=label_color)
        title_label.pack(anchor='w')
        card = tk.Frame(container, bg=card_bg, bd=0, highlightbackground=card_border,
                        highlightcolor=card_border, highlightthickness=1, padx=12, pady=6)
        card.pack(fill='both', expand=True, pady=(2,0))
        return card

    # Scrollable container for controls (left column) inside main_paned
    left_container = tk.Frame(main_paned, bg=frame_color, relief='flat', bd=0)
    left_container.grid_rowconfigure(0, weight=1)
    left_container.grid_rowconfigure(1, weight=0)
    left_container.grid_columnconfigure(0, weight=1)
    left_container.grid_columnconfigure(1, weight=0)

    controls_canvas = tk.Canvas(left_container, bg=frame_color, bd=0, highlightthickness=0, width=900)
    controls_scrollbar = ttk.Scrollbar(left_container, orient='vertical', command=controls_canvas.yview)
    controls_h_scrollbar = ttk.Scrollbar(left_container, orient='horizontal', command=controls_canvas.xview)
    controls_canvas.configure(yscrollcommand=controls_scrollbar.set, xscrollcommand=controls_h_scrollbar.set)

    controls_canvas.grid(row=0, column=0, sticky='nsew')
    controls_scrollbar.grid(row=0, column=1, sticky='ns')
    controls_h_scrollbar.grid(row=1, column=0, sticky='ew')

    top_frame = tk.Frame(controls_canvas, bg=frame_color, relief='flat', bd=0)
    top_frame.grid_columnconfigure(0, weight=1)
    top_frame_window = controls_canvas.create_window((0, 0), window=top_frame, anchor='nw')

    _scroll_region_job = [None]
    _last_controls_width = [0]
    _closing = [False]
    _log_flush_job = [None]
    _calc_flash_job = [None]
    _rec_req_id = [0]
    _sash_job = [None]

    def _apply_controls_scroll_region():
        _scroll_region_job[0] = None
        try:
            if root_run.state() == 'iconic':
                return
            bbox = controls_canvas.bbox('all')
            if bbox:
                controls_canvas.configure(scrollregion=bbox)
        except Exception:
            pass

    def configure_controls_scroll_region(event=None):
        if _scroll_region_job[0] is None:
            _scroll_region_job[0] = root_run.after_idle(_apply_controls_scroll_region)

    top_frame.bind('<Configure>', configure_controls_scroll_region)

    _resize_throttle_job = [None]
    _pending_controls_width = [0]

    def _apply_controls_canvas_resize():
        _resize_throttle_job[0] = None
        canvas_width = _pending_controls_width[0]
        if canvas_width < 120:
            return
        try:
            if root_run.state() == 'iconic':
                return
        except Exception:
            pass
        if abs(canvas_width - _last_controls_width[0]) < 2:
            return
        _last_controls_width[0] = canvas_width
        _update_left_pane_responsive_layout(canvas_width)
        controls_canvas.itemconfig(top_frame_window, width=canvas_width)
        configure_controls_scroll_region()

    def _on_controls_canvas_configure(event):
        canvas_width = event.width
        if canvas_width < 120:
            return
        try:
            if root_run.state() == 'iconic':
                return
        except Exception:
            pass
        if abs(canvas_width - _last_controls_width[0]) < 2:
            return
        _pending_controls_width[0] = canvas_width
        if _resize_throttle_job[0] is not None:
            try:
                root_run.after_cancel(_resize_throttle_job[0])
            except Exception:
                pass
        _resize_throttle_job[0] = root_run.after(20, _apply_controls_canvas_resize)

    controls_canvas.bind('<Configure>', _on_controls_canvas_configure)

    def _on_controls_mousewheel(event):
        try:
            if event.delta:  # Windows
                direction = -1 if event.delta > 0 else 1
            else:  # Linux
                direction = -1 if event.num == 4 else 1
            controls_canvas.yview_scroll(direction * 2, 'units')
        except Exception:
            pass

    def _on_controls_shift_mousewheel(event):
        try:
            if event.delta:  # Windows
                direction = -1 if event.delta > 0 else 1
            else:  # Linux
                direction = -1 if event.num == 4 else 1
            controls_canvas.xview_scroll(direction * 2, 'units')
        except Exception:
            pass

    def _bind_controls_scroll_events(widget):
        widget.bind('<MouseWheel>', _on_controls_mousewheel, add='+')
        widget.bind('<Shift-MouseWheel>', _on_controls_shift_mousewheel, add='+')
        widget.bind('<Button-4>', _on_controls_mousewheel, add='+')
        widget.bind('<Button-5>', _on_controls_mousewheel, add='+')
        widget.bind('<Shift-Button-4>', _on_controls_shift_mousewheel, add='+')
        widget.bind('<Shift-Button-5>', _on_controls_shift_mousewheel, add='+')
        for child in widget.winfo_children():
            _bind_controls_scroll_events(child)

    root_run.minsize(650, 420)  # Allow mouse resizing down to compact size

    main_paned.add(left_container, minsize=430, stretch='always')

    # Vertical PanedWindow for right side allowing mouse-adjustable height between output and plots
    right_column = tk.PanedWindow(
        main_paned,
        orient='vertical',
        sashwidth=8,
        sashpad=2,
        sashrelief='raised',
        showhandle=True,
        handlesize=10,
        sashcursor='sb_v_double_arrow',
        bg='#b8cae4',
        opaqueresize=True
    )
    main_paned.add(right_column, minsize=320, stretch='always')
    
    def show_folder_info():
        create_responsive_text_dialog(
            'Simulation Folder - Help',
            'Simulation Folder:\n\n'
            'Structure your files as follows:\n'
            '  - Root folder: {named as the compound}\n'
            '  - For ionizable acids/bases (dual-species mode):\n'
            '      * neutral/ : neutral PMF (.xvg) and umbrella/pullx trajectories\n'
            '      * ionized/ : ionized PMF (.xvg) and umbrella/pullx trajectories\n'
            '        (If neutral/ lacks pullx trajectories, MD3B warns and falls back to D_c(z).)\n'
            '  - For single-species compounds:\n'
            '      * Place the PMF and umbrella/pullx .xvg files in neutral/ or directly in the root folder.\n\n'
            'Example folder structure:\n\n'
            'C:/path/to/imipramine/\n'
            '                    ├── neutral/\n'
            '                    │         └─ PMF_imipramine.xvg\n'
            '                    │         └─ umbrella0_pullx.xvg\n'
            '                    │         └─ ........................xvg\n'
            '                    │         └─ umbrellaXX_pullx.xvg\n'
            '                    └── ionized/\n'
            '                                └─ PMF_imipramine.xvg\n'
            '                                └─ umbrella0_pullx.xvg\n'
            '                                └─ ........................xvg\n'
            '                                └─ umbrellaXX_pullx.xvg\n',
            width=540,
            height=470,
            font_size=9,
            bold_first_line=True
        )
    
    folder_var = tk.StringVar()
    folder_section = create_section(top_frame, '1 · Simulation Folder', row=0, column=0, columnspan=1)
    folder_section.grid_columnconfigure(1, weight=1)
    tk.Label(folder_section, text='Simulation folder:', bg=card_bg, fg=label_color, font=('Segoe UI', 11, 'bold')).grid(row=0, column=0, sticky='w')
    folder_entry = tk.Entry(folder_section, textvariable=folder_var, width=16, font=body_font, relief='flat', bd=1,
                            highlightthickness=1, highlightbackground='#d0d0d0', highlightcolor='#2E86DE')
    folder_entry.grid(row=0, column=1, sticky='ew', padx=(8,0))
    # Compound name field (unified in the same card as Simulation folder)
    compound_name_var = tk.StringVar()
    tk.Label(folder_section, text='Compound name:', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=1, column=0, sticky='w', pady=(4,0))
    compound_entry = tk.Entry(folder_section, textvariable=compound_name_var, width=16, font=('Segoe UI', 14, 'bold'),
                               fg="#D22E1C", state='readonly', readonlybackground=card_bg, relief='flat', bd=0)
    compound_entry.grid(row=1, column=1, columnspan=3, sticky='ew', padx=(8,0), pady=(4,0))

    recommended_interval_var_run = tk.StringVar(value=' - ')
    recommended_interval_points_run = tk.IntVar(value=0)
    interval_size_var_run = tk.StringVar(value=str(DEFAULT_INTERVAL_POINTS))

    # Flashing "Calculating..." animation
    _calc_flash_states = ['Calculating.', 'Calculating..', 'Calculating...', 'Calculating..', 'Calculating.']
    _calc_flash_idx = [0]  # mutable container so the closure can update it

    def _flash_calculating():
        _calc_flash_job[0] = None
        if _closing[0]:
            return
        try:
            current = recommended_interval_var_run.get()
            if current.startswith('Calculating'):
                recommended_interval_var_run.set(_calc_flash_states[_calc_flash_idx[0] % len(_calc_flash_states)])
                _calc_flash_idx[0] += 1
                recommended_interval_entry.config(fg='#1a8a2e', font=('Segoe UI', 10, 'bold'))
                _calc_flash_job[0] = root_run.after(400, _flash_calculating)
            else:
                _calc_flash_idx[0] = 0
                recommended_interval_entry.config(fg='#7a7a7a', font=('Segoe UI', 10))
        except Exception:
            pass

    def _resolve_target_umbrella_folder(folder_path):
        """Resolve the single species umbrella folder that do_run() will process."""
        if not folder_path or not os.path.isdir(folder_path):
            return None, None
        ionizes_sig = ionizes_var_run.get()
        is_dual = ionizes_sig and (is_acid_var_run.get() or is_base_var_run.get())
        if is_dual:
            ion_dir = os.path.join(folder_path, 'ionized')
            return ('ionized', ion_dir) if os.path.isdir(ion_dir) else (None, None)
        for folder_type, path in (
            ('neutral', os.path.join(folder_path, 'neutral')),
            ('ionized', os.path.join(folder_path, 'ionized')),
            ('main', folder_path),
        ):
            if os.path.isdir(path):
                return folder_type, path
        return None, None

    def update_recommended_interval_display(folder_path, apply_to_entry=False):
        """Run interval optimisation in a background thread so the GUI stays responsive."""
        _rec_req_id[0] += 1
        req_id = _rec_req_id[0]
        recommended_interval_var_run.set('Calculating...')
        recommended_interval_points_run.set(0)
        _calc_flash_idx[0] = 0
        _flash_calculating()  # start flash animation
        if not folder_path:
            recommended_interval_var_run.set('N/A')
            return

        # Read Tk state on main thread before launching worker
        folder_type, target_dir = _resolve_target_umbrella_folder(folder_path)
        mode = optimize_mode_var.get().lower()

        def _worker():
            """Heavy I/O + computation — runs off the main thread."""
            if not target_dir or not os.path.isdir(target_dir):
                def _set_na_dir():
                    if _closing[0] or _rec_req_id[0] != req_id:
                        return
                    recommended_interval_var_run.set('N/A')
                root_run.after(0, _set_na_dir)
                return

            # Collect umbrella/pullx files ONLY from the species folder do_run() will process
            candidate_files = []
            try:
                entries = os.listdir(target_dir)
            except Exception:
                entries = []
            for name in entries:
                lower_name = name.lower()
                if not lower_name.endswith('.xvg'):
                    continue
                if folder_type == 'main':
                    if 'umbrella' in lower_name or 'pullx' in lower_name:
                        candidate_files.append(os.path.join(target_dir, name))
                else:
                    if 'pullx' in lower_name or 'umbrella' in lower_name:
                        candidate_files.append(os.path.join(target_dir, name))
            if not candidate_files:
                def _set_na_empty():
                    if _closing[0] or _rec_req_id[0] != req_id:
                        return
                    recommended_interval_var_run.set('N/A')
                root_run.after(0, _set_na_empty)
                return

            # Use the same optimizer the run uses, with a silent logger
            def silent_logger(*args, **kwargs):
                return

            rec_size = None
            detected_dt = None
            try:
                rec_size, opt_diag = optimize_interval_size(candidate_files, logger=silent_logger, mode=mode)
                if isinstance(opt_diag, dict) and opt_diag.get('dt_ps'):
                    detected_dt = float(opt_diag['dt_ps'])
            except Exception:
                pass

            # Fallback: single-file estimate if full optimization fails
            if not rec_size:
                try:
                    first_file = candidate_files[0]
                    t_first, z_first = read_xvg_columns(first_file)
                    detected_dt = detect_timestep_from_time(t_first)
                    if len(z_first) >= 10 and detected_dt:
                        rec_size, _ = recommend_interval_size(z_first, detected_dt)
                except Exception:
                    pass

            # Push result back to the GUI thread
            def _update_gui():
                if _closing[0] or _rec_req_id[0] != req_id:
                    return
                if rec_size:
                    recommended_interval_points_run.set(int(rec_size))
                    if detected_dt:
                        recommended_interval_var_run.set(f"{rec_size} pts (~{rec_size * detected_dt:.1f} ps)")
                    else:
                        recommended_interval_var_run.set(f"{rec_size} pts")
                    if apply_to_entry:
                        interval_size_var_run.set(str(int(rec_size)))
                else:
                    recommended_interval_var_run.set('N/A')

            if not _closing[0]:
                root_run.after(0, _update_gui)

        threading.Thread(target=_worker, daemon=True).start()
    
    def browse_folder_run():
        d = filedialog.askdirectory(title='Select Simulation Folder')
        if d:
            folder_var.set(d)
            # Extract compound name from folder path
            compound_name = os.path.basename(d)
            compound_name_var.set(compound_name)
            # Auto-search for PMF and pullx/umbrella .xvg in neutral/ionized subfolders, with root fallback
            neutral_sub = os.path.join(d, 'neutral')
            ionized_sub = os.path.join(d, 'ionized')

            if os.path.isdir(ionized_sub):
                ion_entries = os.listdir(ionized_sub)
                ionized_pmf = [os.path.join(ionized_sub, f) for f in ion_entries if 'pmf' in f.lower() and f.lower().endswith('.xvg')]
                ionized_pullx = [os.path.join(ionized_sub, f) for f in ion_entries if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())]
                pmf_ionized_var_run.set(ionized_pmf[0] if ionized_pmf else 'No PMF file found')
                ionized_pullx_var_run.set(ionized_pullx[0] if ionized_pullx else 'No pullx.xvg file found')
            else:
                pmf_ionized_var_run.set(' - ')
                ionized_pullx_var_run.set(' - ')

            root_entries = os.listdir(d)
            root_pmf = [os.path.join(d, f) for f in root_entries if 'pmf' in f.lower() and f.lower().endswith('.xvg')]
            root_pullx = [os.path.join(d, f) for f in root_entries if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())]

            if os.path.isdir(neutral_sub):
                neu_entries = os.listdir(neutral_sub)
                neutral_pmf = [os.path.join(neutral_sub, f) for f in neu_entries if 'pmf' in f.lower() and f.lower().endswith('.xvg')]
                neutral_pullx = [os.path.join(neutral_sub, f) for f in neu_entries if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())]
                pmf_neutral_var_run.set(neutral_pmf[0] if neutral_pmf else 'No PMF file found')
                neutral_pullx_var_run.set(neutral_pullx[0] if neutral_pullx else 'No pullx.xvg file found')
            elif root_pmf or root_pullx:
                # Reconcile with do_run root-folder fallback for single-species runs
                pmf_neutral_var_run.set(root_pmf[0] if root_pmf else 'No PMF file found')
                neutral_pullx_var_run.set(root_pullx[0] if root_pullx else 'No pullx.xvg file found')
                if ionizes_var_run.get():
                    messagebox.showwarning(
                        'Root folder detected',
                        "No 'neutral' subfolder found; using .xvg files from the root folder.\n\n"
                        "For single-species calculations, select 'No (treat as single species)'. "
                        "For acid/base dual-species correction, place files in 'ionized/' and 'neutral/' subfolders."
                    )
            else:
                pmf_neutral_var_run.set('No neutral folder found')
                neutral_pullx_var_run.set('No neutral folder found')
                if not os.path.isdir(ionized_sub):
                    messagebox.showerror(
                        'Folder structure error',
                        "No 'neutral/' or 'ionized/' subfolders and no .xvg files were found in the selected folder."
                    )
            if auto_optimize_interval_var.get():
                update_recommended_interval_display(d)
            else:
                _rec_req_id[0] += 1
                recommended_interval_var_run.set(' - ')
                recommended_interval_points_run.set(0)
    
    browse_folder_btn = tk.Button(
        folder_section,
        text='Browse',
        fg='white',
        bg=browse_color,
        font=('Segoe UI', 10, 'bold'),
        relief='raised',
        bd=2,
        cursor='hand2',
        command=browse_folder_run,
        padx=12,
        pady=2,
        activebackground='#0d4266',
        activeforeground='white'
    )
    help_buttons = []

    def create_help_button(parent, command):
        btn = tk.Button(
            parent,
            text='help',
            command=command,
            bg='#e8f0fe',
            fg='#135989',
            activebackground='#135989',
            activeforeground='white',
            font=('Segoe UI', 9, 'bold'),
            relief='solid',
            bd=1,
            padx=8,
            pady=1,
            cursor='hand2'
        )
        btn.bind('<Enter>', lambda e: btn.config(bg='#d2e3fc', fg='#0d4266'))
        btn.bind('<Leave>', lambda e: btn.config(bg='#e8f0fe', fg='#135989'))
        help_buttons.append(btn)
        return btn

    browse_folder_btn.grid(row=0, column=2, padx=(10,0))
    info_btn = create_help_button(folder_section, show_folder_info)
    info_btn.grid(row=0, column=3, padx=(6,0))
    
    simulation_section = create_section(top_frame, '2 · Simulation Settings', row=2, column=0, columnspan=1)
    simulation_section.grid_columnconfigure(2, weight=1)
    # First row: temperature on the left, interval size on the right
    tk.Label(simulation_section, text='Simulation temperature (K):', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=0, column=0, sticky='w')

    def show_temp_info():
        create_responsive_text_dialog(
            'Temperature & Interval - Help',
            'Temperature (K):\n'
            '  Enter the exact thermostat temperature used in the MD simulation (200-1000 K, e.g., 310 K),\n'
            '  which sets kBT for PMF scaling and permeability integration.\n\n'
            'Interval size (timestep points):\n'
            '  Controls how many trajectory points are grouped into each block when fitting tau_z and D(z).\n'
            '  The default is 50,000 points, and the timestep (dt) is detected automatically per trajectory.\n'
            '  The textbox remains directly editable at all times; typing a value or clicking "Use recommended"\n'
            '  / "Use default" switches to manual mode without erasing a computed recommendation.\n',
            width=540,
            height=300,
            font_size=9
        )

    temp_var_run = tk.DoubleVar()
    temp_entry_var_run = tk.StringVar(value="")
    temp_entry_run = tk.Entry(simulation_section, textvariable=temp_entry_var_run, width=12, font=body_font,
                              relief='solid', bd=1, highlightthickness=1, highlightbackground='#d0d0d0', highlightcolor='#2E86DE')
    temp_entry_run.grid(row=0, column=1, sticky='w', padx=(8,12))

    tk.Label(simulation_section, text='Interval size (timestep points):', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=1, column=0, sticky='w', pady=(6,0))
    interval_entry_run = tk.Entry(simulation_section, textvariable=interval_size_var_run, width=12, font=body_font,
                                  relief='solid', bd=1, highlightthickness=1, highlightbackground='#d0d0d0', highlightcolor='#2E86DE')
    interval_entry_run.grid(row=1, column=1, sticky='w', padx=(8,0), pady=(6,0))

    # Auto-optimize checkbox state (declared early so manual edits & button helpers can switch modes)
    auto_optimize_interval_var = tk.BooleanVar(value=False)

    def _switch_to_manual_interval():
        """Switch to manual interval mode without erasing an already-computed recommendation."""
        if auto_optimize_interval_var.get():
            auto_optimize_interval_var.set(False)
        interval_entry_run.config(state='normal', bg='white')
        try:
            optimize_mode_combo.config(state='disabled')
        except Exception:
            pass

    _nav_keys = frozenset({
        'Left', 'Right', 'Up', 'Down', 'Home', 'End', 'Tab',
        'Shift_L', 'Shift_R', 'Control_L', 'Control_R', 'Alt_L', 'Alt_R', 'Escape',
    })

    def _on_interval_entry_key(event):
        if event.keysym in _nav_keys:
            return
        if (event.state & 0x4) and event.keysym.lower() in ('c', 'a'):
            return
        if auto_optimize_interval_var.get():
            _switch_to_manual_interval()

    interval_entry_run.bind('<Key>', _on_interval_entry_key, add='+')
    interval_entry_run.bind('<<Paste>>', lambda e: _switch_to_manual_interval() if auto_optimize_interval_var.get() else None, add='+')
    interval_entry_run.bind('<<Cut>>', lambda e: _switch_to_manual_interval() if auto_optimize_interval_var.get() else None, add='+')

    def _apply_recommended_interval():
        _switch_to_manual_interval()
        rec_pts = recommended_interval_points_run.get()
        if rec_pts > 0:
            interval_size_var_run.set(str(rec_pts))
            interval_entry_run.focus_set()
        else:
            current_folder = folder_var.get().strip()
            if current_folder and os.path.isdir(current_folder):
                update_recommended_interval_display(current_folder, apply_to_entry=True)

    def _apply_default_interval():
        _switch_to_manual_interval()
        interval_size_var_run.set(str(DEFAULT_INTERVAL_POINTS))
        interval_entry_run.focus_set()

    interval_actions_frame = tk.Frame(simulation_section, bg=card_bg)
    interval_actions_frame.grid(row=1, column=2, sticky='w', padx=(10,0), pady=(6,0))
    tk.Label(interval_actions_frame, text=f'(Default: {DEFAULT_INTERVAL_POINTS} points)', bg=card_bg, fg=label_color,
             font=('Segoe UI', 10)).pack(side='left', padx=(0,10))
    use_recommended_btn = tk.Button(
        interval_actions_frame,
        text='Use recommended',
        fg='white',
        bg=browse_color,
        font=('Segoe UI', 10, 'bold'),
        relief='raised',
        bd=2,
        cursor='hand2',
        command=_apply_recommended_interval,
        padx=10,
        pady=2,
        activebackground='#0d4266',
        activeforeground='white'
    )
    use_recommended_btn.pack(side='left', padx=(0,6))
    use_default_btn = tk.Button(
        interval_actions_frame,
        text='Use default',
        fg='white',
        bg=browse_color,
        font=('Segoe UI', 10, 'bold'),
        relief='raised',
        bd=2,
        cursor='hand2',
        command=_apply_default_interval,
        padx=10,
        pady=2,
        activebackground='#0d4266',
        activeforeground='white'
    )
    use_default_btn.pack(side='left')
    
    def toggle_interval_entry():
        """Keep interval entry editable; toggle optimizer mode and refresh recommendation when Auto-optimize is enabled."""
        interval_entry_run.config(state='normal', bg='white')
        if auto_optimize_interval_var.get():
            optimize_mode_combo.config(state='readonly')
            # Trigger optimization if a folder is already selected
            current_folder = folder_var.get().strip()
            if current_folder and os.path.isdir(current_folder):
                update_recommended_interval_display(current_folder)
        else:
            optimize_mode_combo.config(state='disabled')
    
    def show_auto_optimize_info():
        create_responsive_text_dialog(
            'Auto-optimize interval',
            'Auto-Optimize Interval Size (target_blocks_v3)\n\n'
            'Auto-optimize is unchecked by default (manual mode defaults to 50,000 points).\n'
            'When checked, MD3B automatically selects the block length for the active species\n'
            'folder using trajectory length, dynamically detected dt, and correlation times:\n\n'
            'How target_blocks_v3 works:\n'
            '• Analyzes whole-trajectory autocorrelation times (τZ), preserving slow membrane-core windows\n'
            '• Starts at max(min_length // 10, min(1000, min_length)) — targeting 10 blocks/window with no 15,000-point cap\n'
            '• If shorter than 50× p90(τZ), lengthens up to min_length // 5 (down to 5 blocks/window)\n'
            '• Logs a warning if trajectories remain too short and reports block-level ACF fit diagnostics\n'
            '• Switching between Fast and Thorough mode automatically refreshes the preview\n\n'
            'Manual mode & editable textbox:\n'
            '• The interval textbox stays editable even while Auto-optimize is checked; typing or clicking\n'
            '  "Use recommended" / "Use default" switches to manual mode while keeping any computed\n'
            '  recommendation visible.\n'
            '• Specify your own interval size (in points) for consistent comparison across datasets.\n'
            '• Warns before running if the interval gives < 5 blocks/window or block length < 50× τZ.',
            width=660,
            height=450,
            font_size=10,
            bold_first_line=True
        )

    # Recommended interval moved to its own line, left-aligned under the other fields
    recommended_interval_label = tk.Label(simulation_section, text='Recommended interval:', bg=card_bg, fg=label_color,
                                          font=('Segoe UI', 11, 'bold'))
    recommended_interval_label.grid(row=3, column=0, sticky='w', pady=(6,0))
    recommended_interval_entry = tk.Entry(
        simulation_section,
        textvariable=recommended_interval_var_run,
        width=18,
        font=('Segoe UI', 10),
        state='readonly',
        readonlybackground=card_bg,
        relief='flat',
        bd=0,
        highlightthickness=0,
        fg='#7a7a7a'
    )
    recommended_interval_entry.grid(row=3, column=1, sticky='w', padx=(8,0), pady=(6,0))

    optimize_actions_frame = tk.Frame(simulation_section, bg=card_bg)
    optimize_actions_frame.grid(row=3, column=2, sticky='w', padx=(10,0), pady=(6,0))
    create_help_button(optimize_actions_frame, show_temp_info).pack(side='left', padx=(0,12))
    auto_optimize_check = tk.Checkbutton(
        optimize_actions_frame,
        text='Auto-optimize',
        variable=auto_optimize_interval_var,
        command=toggle_interval_entry,
        bg=card_bg,
        fg=label_color,
        font=('Segoe UI', 10, 'bold'),
        selectcolor=card_bg,
        activebackground=card_bg,
        activeforeground=label_color,
        cursor='hand2'
    )
    auto_optimize_check.pack(side='left', padx=(0,6))
    optimize_mode_var = tk.StringVar(value='Fast')
    optimize_mode_combo = ttk.Combobox(
        optimize_actions_frame,
        textvariable=optimize_mode_var,
        values=['Fast', 'Thorough'],
        state='readonly',
        width=9,
        font=('Segoe UI', 9)
    )
    optimize_mode_combo.pack(side='left', padx=(0,6))

    def _on_optimize_mode_selected(event=None):
        if auto_optimize_interval_var.get():
            current_folder = folder_var.get().strip()
            if current_folder and os.path.isdir(current_folder):
                update_recommended_interval_display(current_folder)

    optimize_mode_combo.bind('<<ComboboxSelected>>', _on_optimize_mode_selected)
    create_help_button(optimize_actions_frame, show_auto_optimize_info).pack(side='left')

    # Set initial state (enabled entry since auto_optimize defaults to False)
    toggle_interval_entry()

    # PMF energy unit override (G1.3) and bulk water Z cutoff (G1.4)
    tk.Label(simulation_section, text='PMF energy unit:', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=5, column=0, sticky='w', pady=(6,0))
    pmf_unit_var_run = tk.StringVar(value='Auto')
    pmf_unit_combo = ttk.Combobox(
        simulation_section,
        textvariable=pmf_unit_var_run,
        values=['Auto', 'kJ/mol', 'kcal/mol'],
        state='readonly',
        width=10,
        font=('Segoe UI', 9)
    )
    pmf_unit_combo.grid(row=5, column=1, sticky='w', padx=(8,0), pady=(6,0))

    pmf_bulk_frame = tk.Frame(simulation_section, bg=card_bg)
    pmf_bulk_frame.grid(row=5, column=2, sticky='w', padx=(10,0), pady=(6,0))
    tk.Label(pmf_bulk_frame, text='Bulk Z cutoff (nm):', bg=card_bg, fg=label_color,
             font=('Segoe UI', 10, 'bold')).pack(side='left', padx=(0,6))
    bulk_z_cutoff_var_run = tk.StringVar(value='3.5')
    bulk_z_entry_run = tk.Entry(
        pmf_bulk_frame,
        textvariable=bulk_z_cutoff_var_run,
        width=7,
        font=body_font,
        relief='solid',
        bd=1,
        highlightthickness=1,
        highlightbackground='#d0d0d0',
        highlightcolor='#2E86DE'
    )
    bulk_z_entry_run.pack(side='left')

    # Bilayer integration domain toggle (G1.5)
    half_bilayer_var_run = tk.BooleanVar(value=False)
    half_bilayer_check = tk.Checkbutton(
        simulation_section,
        text='Symmetrized half-bilayer: multiply resistance by 2',
        variable=half_bilayer_var_run,
        bg=card_bg,
        fg=label_color,
        font=('Segoe UI', 10, 'bold'),
        selectcolor=card_bg,
        activebackground=card_bg,
        activeforeground=label_color,
        cursor='hand2'
    )
    half_bilayer_check.grid(row=7, column=0, columnspan=3, sticky='w', pady=(6,0))
    
    def on_entry_change_run(event=None):
        raw = temp_entry_var_run.get().strip()
        if not raw:
            temp_entry_var_run.set("")
            return
        try:
            v = float(raw)
            if 200.0 <= v <= 1000.0:
                temp_var_run.set(v)
            else:
                prev = temp_var_run.get()
                temp_entry_var_run.set(f"{prev:.2f}" if 200.0 <= prev <= 1000.0 else "")
        except Exception:
            prev = temp_var_run.get()
            temp_entry_var_run.set(f"{prev:.2f}" if 200.0 <= prev <= 1000.0 else "")
    
    temp_entry_run.bind('<Return>', lambda e: on_entry_change_run())
    temp_entry_run.bind('<FocusOut>', lambda e: on_entry_change_run())

    ionizes_var_run = tk.BooleanVar(value=True)
    ionization_section = create_section(top_frame, '3 · Ionization & pKa Settings', row=3, column=0, columnspan=1)
    ionization_section.grid_columnconfigure(2, weight=1)
    tk.Label(ionization_section, text='Compound is an acid or base?', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=0, column=0, sticky='w')
    ionization_frame = tk.Frame(ionization_section, bg=card_bg)
    ionization_frame.grid(row=0, column=1, columnspan=2, sticky='w', padx=(10,0))
    ionize_yes_rb = tk.Radiobutton(ionization_frame, text='Yes', variable=ionizes_var_run, value=True, bg=card_bg,
                                    fg=label_color, font=('Segoe UI', 11, 'bold'), activebackground=card_bg)
    ionize_yes_rb.pack(side='left', padx=10)
    ionize_no_rb = tk.Radiobutton(ionization_frame, text='No (treat as single species)', variable=ionizes_var_run, value=False,
                                   bg=card_bg, fg=label_color, font=('Segoe UI', 11, 'bold'), activebackground=card_bg)
    ionize_no_rb.pack(side='left', padx=10)

    pka_label = tk.Label(ionization_section, text='Compound pKa & pH:', bg=card_bg, fg=label_color,
                         font=('Segoe UI', 11, 'bold'))
    pka_label.grid(row=1, column=0, sticky='w', pady=(6,0))
    pka_ph_frame = tk.Frame(ionization_section, bg=card_bg)
    pka_ph_frame.grid(row=1, column=1, sticky='w', padx=(4,4), pady=(6,0))
    pka_var_run = tk.StringVar()
    pka_entry_run = tk.Entry(pka_ph_frame, textvariable=pka_var_run, width=8, font=body_font,
                             relief='solid', bd=1, highlightthickness=1, highlightbackground='#d0d0d0',
                             highlightcolor='#2E86DE')
    pka_entry_run.pack(side='left')
    tk.Label(pka_ph_frame, text='pH:', bg=card_bg, fg=label_color,
             font=('Segoe UI', 10, 'bold')).pack(side='left', padx=(8,4))
    ph_var_run = tk.StringVar(value=str(DEFAULT_PH))
    ph_entry_run = tk.Entry(pka_ph_frame, textvariable=ph_var_run, width=6, font=body_font,
                            relief='solid', bd=1, highlightthickness=1, highlightbackground='#d0d0d0',
                            highlightcolor='#2E86DE')
    ph_entry_run.pack(side='left')

    ionization_mode_group = tk.Frame(ionization_section, bg=card_bg)
    ionization_mode_group.grid(row=1, column=2, sticky='w', padx=(8,0), pady=(6,0))
    ionization_mode_label = tk.Label(ionization_mode_group, text='Select ionization mode:', bg=card_bg, fg=label_color,
                                     font=('Segoe UI', 11, 'bold'))
    ionization_mode_label.pack(side='left', padx=(0,6))
    species_frame = tk.Frame(ionization_mode_group, bg=card_bg)
    species_frame.pack(side='left')
    is_acid_var_run = tk.BooleanVar(value=True)
    is_base_var_run = tk.BooleanVar(value=False)

    def toggle_species(selection):
        if selection == 'acid':
            if is_acid_var_run.get():
                is_base_var_run.set(False)
            elif not is_base_var_run.get():
                # Prevent both from being False; default back to acid
                is_acid_var_run.set(True)
        else:
            if is_base_var_run.get():
                is_acid_var_run.set(False)
            elif not is_acid_var_run.get():
                is_base_var_run.set(True)
    acid_checkbox = tk.Checkbutton(
        species_frame,
        text='Compound is an acid',
        variable=is_acid_var_run,
        onvalue=True,
        offvalue=False,
        bg=card_bg,
        fg='#8B1A1A',
        selectcolor=card_bg,
        font=('Segoe UI', 10, 'bold'),
        activebackground=card_bg,
        cursor='hand2',
        command=lambda: toggle_species('acid')
    )
    acid_checkbox.pack(side='left', padx=(0,16))
    base_checkbox = tk.Checkbutton(
        species_frame,
        text='Compound is a base',
        variable=is_base_var_run,
        onvalue=True,
        offvalue=False,
        bg=card_bg,
        fg='#1B4F72',
        selectcolor=card_bg,
        font=('Segoe UI', 10, 'bold'),
        activebackground=card_bg,
        cursor='hand2',
        command=lambda: toggle_species('base')
    )
    base_checkbox.pack(side='left')
    
    pmf_ionized_var_run = tk.StringVar()
    # Unified section for ionized and neutral files
    ionized_section = create_section(top_frame, '4 · Ionized and neutral files (auto-detected)', row=4, column=0, columnspan=1)
    ionized_section.grid_columnconfigure(1, weight=1)
    ionized_section.grid_columnconfigure(3, weight=1)
    # Row 0: ionized files
    ionized_pmf_label = tk.Label(ionized_section, text='Ionized PMF file:', bg=card_bg, fg=label_color, font=('Segoe UI', 10, 'bold'))
    ionized_pmf_label.grid(row=0, column=0, sticky='w')
    ionized_pmf_entry = tk.Entry(ionized_section, textvariable=pmf_ionized_var_run, width=16, font=body_font, state='readonly',
                                 readonlybackground=card_bg, relief='flat', bd=0, highlightthickness=0)
    ionized_pmf_entry.grid(row=0, column=1, sticky='ew', padx=(6,10))
    ionized_pullx_label = tk.Label(ionized_section, text='Ionized pullx.xvg file:', bg=card_bg, fg=label_color, font=('Segoe UI', 10, 'bold'))
    ionized_pullx_label.grid(row=0, column=2, sticky='w', padx=(12,0))
    ionized_pullx_var_run = tk.StringVar()
    ionized_pullx_entry = tk.Entry(ionized_section, textvariable=ionized_pullx_var_run, width=16, font=body_font, state='readonly',
                                   readonlybackground=card_bg, relief='flat', bd=0, highlightthickness=0)
    ionized_pullx_entry.grid(row=0, column=3, sticky='ew', padx=(6,0))

    regression_section = create_section(top_frame, '5 · Coefficients for empirical correction', row=6, column=0, columnspan=1)
    regression_section.grid_columnconfigure(5, weight=1)
    tk.Label(regression_section, text='LogBB regression:', bg=card_bg, fg=label_color,
             font=('Segoe UI', 11, 'bold')).grid(row=0, column=0, sticky='w')
    tk.Label(regression_section, text='Intercept', bg=card_bg, fg=label_color, font=('Segoe UI', 10)).grid(row=0, column=1, sticky='w', padx=(10,2))
    logbb_intercept_var = tk.StringVar(value=f"{LOGBB_INTERCEPT_DEFAULT:.4f}")
    logbb_intercept_entry = tk.Entry(regression_section, textvariable=logbb_intercept_var, width=10, font=body_font, relief='solid', bd=1,
                                     highlightthickness=1, highlightbackground='#d0d0d0', highlightcolor='#2E86DE')
    logbb_intercept_entry.grid(row=0, column=2, sticky='w')
    tk.Label(regression_section, text='Slope', bg=card_bg, fg=label_color, font=('Segoe UI', 10)).grid(row=0, column=3, sticky='w', padx=(12,2))
    logbb_slope_var = tk.StringVar(value=f"{LOGBB_SLOPE_DEFAULT:.4f}")
    logbb_slope_entry = tk.Entry(regression_section, textvariable=logbb_slope_var, width=10, font=body_font, relief='solid', bd=1,
                                 highlightthickness=1, highlightbackground='#d0d0d0', highlightcolor='#2E86DE')
    logbb_slope_entry.grid(row=0, column=4, sticky='w')

    regression_equation_label = tk.Label(regression_section, text='Linear regression for empirical correction:', bg=card_bg, fg=label_color,
                                         font=('Segoe UI', 10))
    regression_equation_label.grid(row=2, column=0, columnspan=2, sticky='w', pady=(6,0))
    logbb_equation_var = tk.StringVar(value=f"LogBB = (LogPeff - {LOGBB_INTERCEPT_DEFAULT:.4f}) / {LOGBB_SLOPE_DEFAULT:.4f}")
    logbb_equation_entry = tk.Entry(regression_section, textvariable=logbb_equation_var, width=28, font=body_font, relief='flat', bd=0,
                                    state='readonly', readonlybackground=card_bg, fg=label_color, borderwidth=0)
    logbb_equation_entry.grid(row=2, column=2, columnspan=4, sticky='ew', padx=(6,0), pady=(6,0))

    def apply_logbb_regression():
        try:
            intercept_val = float(logbb_intercept_var.get().strip())
            slope_val = float(logbb_slope_var.get().strip())
        except Exception:
            messagebox.showerror('Regression error', 'Intercept and slope must be numeric values.')
            return False
        if slope_val == 0:
            messagebox.showerror('Regression error', 'Slope must be non-zero.')
            return False
        logbb_intercept_var.set(f"{intercept_val:.4f}")
        logbb_slope_var.set(f"{slope_val:.4f}")
        logbb_equation_var.set(f"LogBB = (LogPeff - {intercept_val:.4f}) / {slope_val:.4f}")
        return True

    def reset_logbb_regression():
        logbb_intercept_var.set(f"{LOGBB_INTERCEPT_DEFAULT:.4f}")
        logbb_slope_var.set(f"{LOGBB_SLOPE_DEFAULT:.4f}")
        logbb_equation_var.set(
            f"LogBB = (LogPeff - {LOGBB_INTERCEPT_DEFAULT:.4f}) / {LOGBB_SLOPE_DEFAULT:.4f}"
        )

    regression_btns_frame = tk.Frame(regression_section, bg=card_bg)
    regression_btns_frame.grid(row=0, column=5, sticky='w', padx=(12,0))
    tk.Button(regression_btns_frame, text='Apply changes', command=apply_logbb_regression, fg='white', bg=browse_color,
              font=('Segoe UI', 10, 'bold'), relief='raised', bd=2, cursor='hand2', padx=8, pady=2,
              activebackground='#0d4266', activeforeground='white').pack(side='left', padx=(0,6))
    tk.Button(regression_btns_frame, text='Reset to defaults', command=reset_logbb_regression, fg='white', bg=browse_color,
              font=('Segoe UI', 10, 'bold'), relief='raised', bd=2, cursor='hand2', padx=8, pady=2,
              activebackground='#0d4266', activeforeground='white').pack(side='left')

    pmf_neutral_var_run = tk.StringVar()
    neutral_pullx_var_run = tk.StringVar()
    # Row 1: neutral files, inside the same unified section
    neutral_pmf_label = tk.Label(ionized_section, text='Neutral PMF file:', bg=card_bg, fg=label_color, font=('Segoe UI', 10, 'bold'))
    neutral_pmf_label.grid(row=1, column=0, sticky='w', pady=(4,0))
    pmf_neutral_entry = tk.Entry(ionized_section, textvariable=pmf_neutral_var_run, width=16, font=body_font, state='readonly',
                                 readonlybackground=card_bg, relief='flat', bd=0)
    pmf_neutral_entry.grid(row=1, column=1, sticky='ew', padx=(6,10), pady=(4,0))
    neutral_pullx_label = tk.Label(ionized_section, text='Neutral pullx.xvg file:', bg=card_bg, fg=label_color, font=('Segoe UI', 10, 'bold'))
    neutral_pullx_label.grid(row=1, column=2, sticky='w', padx=(12,0), pady=(4,0))
    neutral_pullx_entry = tk.Entry(ionized_section, textvariable=neutral_pullx_var_run, width=16, font=body_font, state='readonly',
                                   readonlybackground=card_bg, relief='flat', bd=0)
    neutral_pullx_entry.grid(row=1, column=3, sticky='ew', padx=(6,0), pady=(4,0))

    _responsive_layout_state = {'stage': 0, 'help_sz': 8}

    def _update_left_pane_responsive_layout(canvas_width):
        # 4 responsive stages based on exact measured section widths:
        # Stage 0 (>= 885px): all sections on single rows (reqwidth = 879px)
        # Stage 1 (805..884px): Section 3 ionization_mode_group wraps (reqwidth = 798px)
        # Stage 2 (600..804px): Section 2 & Section 5 action groups wrap (reqwidth = 593px)
        # Stage 3 (< 600px): Section 3, Section 4, and Section 5 sub-rows stack (reqwidth = 420px)
        if canvas_width >= 885:
            stage = 0
        elif canvas_width >= 805:
            stage = 1
        elif canvas_width >= 600:
            stage = 2
        else:
            stage = 3

        if _responsive_layout_state['stage'] != stage:
            _responsive_layout_state['stage'] = stage

            # Section 2 & Section 5 buttons wrap at stage >= 2 (< 805px)
            if stage >= 2:
                interval_actions_frame.grid_configure(row=2, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(4,0))
                optimize_actions_frame.grid_configure(row=4, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(4,0))
                pmf_bulk_frame.grid_configure(row=6, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(4,0))
                regression_btns_frame.grid_configure(row=1, column=0, columnspan=5, sticky='w', padx=(0,0), pady=(6,0))
            else:
                interval_actions_frame.grid_configure(row=1, column=2, columnspan=1, sticky='w', padx=(10,0), pady=(6,0))
                optimize_actions_frame.grid_configure(row=3, column=2, columnspan=1, sticky='w', padx=(10,0), pady=(6,0))
                pmf_bulk_frame.grid_configure(row=5, column=2, columnspan=1, sticky='w', padx=(10,0), pady=(6,0))
                regression_btns_frame.grid_configure(row=0, column=5, columnspan=1, sticky='w', padx=(12,0), pady=(0,0))

            # Section 3, Section 4, and Section 5 equation wrap at stage 3 (< 600px) vs stage 1/2 vs stage 0
            if stage == 0:
                ionization_frame.grid_configure(row=0, column=1, columnspan=2, sticky='w', padx=(10,0), pady=(0,0))
                pka_label.grid_configure(row=1, column=0, sticky='w', pady=(6,0))
                pka_ph_frame.grid_configure(row=1, column=1, sticky='w', padx=(4,4), pady=(6,0))
                ionization_mode_group.grid_configure(row=1, column=2, columnspan=1, sticky='w', padx=(8,0), pady=(6,0))
                ionization_mode_label.pack_configure(side='left', anchor='center', padx=(0,6), pady=(0,0))
                species_frame.pack_configure(side='left', anchor='center', pady=(0,0))
            elif stage in (1, 2):
                ionization_frame.grid_configure(row=0, column=1, columnspan=2, sticky='w', padx=(10,0), pady=(0,0))
                pka_label.grid_configure(row=1, column=0, sticky='w', pady=(6,0))
                pka_ph_frame.grid_configure(row=1, column=1, sticky='w', padx=(4,4), pady=(6,0))
                ionization_mode_group.grid_configure(row=2, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(6,0))
                ionization_mode_label.pack_configure(side='left', anchor='center', padx=(0,6), pady=(0,0))
                species_frame.pack_configure(side='left', anchor='center', pady=(0,0))
            else:
                ionization_frame.grid_configure(row=1, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(4,0))
                pka_label.grid_configure(row=2, column=0, sticky='w', pady=(6,0))
                pka_ph_frame.grid_configure(row=2, column=1, sticky='w', padx=(4,4), pady=(6,0))
                ionization_mode_group.grid_configure(row=3, column=0, columnspan=3, sticky='w', padx=(0,0), pady=(6,0))
                ionization_mode_label.pack_configure(side='top', anchor='w', padx=(0,0), pady=(0,2))
                species_frame.pack_configure(side='top', anchor='w', pady=(0,0))

            if stage == 3:
                ionized_pmf_label.grid_configure(row=0, column=0, sticky='w', pady=(0,0))
                ionized_pmf_entry.grid_configure(row=0, column=1, columnspan=3, sticky='ew', padx=(6,0), pady=(0,0))
                ionized_pullx_label.grid_configure(row=1, column=0, sticky='w', padx=(0,0), pady=(4,0))
                ionized_pullx_entry.grid_configure(row=1, column=1, columnspan=3, sticky='ew', padx=(6,0), pady=(4,0))
                neutral_pmf_label.grid_configure(row=2, column=0, sticky='w', pady=(4,0))
                pmf_neutral_entry.grid_configure(row=2, column=1, columnspan=3, sticky='ew', padx=(6,0), pady=(4,0))
                neutral_pullx_label.grid_configure(row=3, column=0, sticky='w', padx=(0,0), pady=(4,0))
                neutral_pullx_entry.grid_configure(row=3, column=1, columnspan=3, sticky='ew', padx=(6,0), pady=(4,0))

                regression_equation_label.grid_configure(row=2, column=0, columnspan=5, sticky='w', pady=(6,0))
                logbb_equation_entry.grid_configure(row=3, column=0, columnspan=5, sticky='ew', padx=(0,0), pady=(2,0))
            else:
                ionized_pmf_label.grid_configure(row=0, column=0, sticky='w', pady=(0,0))
                ionized_pmf_entry.grid_configure(row=0, column=1, columnspan=1, sticky='ew', padx=(6,10), pady=(0,0))
                ionized_pullx_label.grid_configure(row=0, column=2, sticky='w', padx=(12,0), pady=(0,0))
                ionized_pullx_entry.grid_configure(row=0, column=3, columnspan=1, sticky='ew', padx=(6,0), pady=(0,0))
                neutral_pmf_label.grid_configure(row=1, column=0, sticky='w', pady=(4,0))
                pmf_neutral_entry.grid_configure(row=1, column=1, columnspan=1, sticky='ew', padx=(6,10), pady=(4,0))
                neutral_pullx_label.grid_configure(row=1, column=2, sticky='w', padx=(12,0), pady=(4,0))
                neutral_pullx_entry.grid_configure(row=1, column=3, columnspan=1, sticky='ew', padx=(6,0), pady=(4,0))

                regression_equation_label.grid_configure(row=2, column=0, columnspan=2, sticky='w', pady=(6,0))
                logbb_equation_entry.grid_configure(row=2, column=2, columnspan=4, sticky='ew', padx=(6,0), pady=(6,0))

        new_padx = 6 if canvas_width < 600 else 8
        if _responsive_layout_state['help_sz'] != new_padx:
            _responsive_layout_state['help_sz'] = new_padx
            for btn in help_buttons:
                try:
                    btn.configure(padx=new_padx)
                except Exception:
                    pass

    _updating_ionization_mode = [False]
    _last_ionizes_for_opt = [ionizes_var_run.get()]

    def update_ionization_mode(*args):
        if _updating_ionization_mode[0]:
            return
        _updating_ionization_mode[0] = True
        try:
            ionizes = ionizes_var_run.get()
            if ionizes and not (is_acid_var_run.get() or is_base_var_run.get()):
                is_acid_var_run.set(True)
            has_species = is_acid_var_run.get() or is_base_var_run.get()
            pka_state = 'normal' if (ionizes and has_species) else 'disabled'
            ionized_state = 'readonly' if ionizes else 'disabled'
            neutral_state = 'readonly'
            if not ionizes:
                pka_var_run.set('')
                is_acid_var_run.set(False)
                is_base_var_run.set(False)
            elif not has_species:
                pka_var_run.set('')
            if pka_entry_run:
                pka_entry_run.config(state=pka_state)
            if ph_entry_run:
                ph_entry_run.config(state=pka_state)
            for checkbox in (acid_checkbox, base_checkbox):
                checkbox.config(state='normal' if ionizes else 'disabled')
            ionized_pmf_entry.config(state=ionized_state)
            ionized_pullx_entry.config(state=ionized_state)
            pmf_neutral_entry.config(state=neutral_state)
            neutral_pullx_entry.config(state=neutral_state)

            if _last_ionizes_for_opt[0] != ionizes:
                _last_ionizes_for_opt[0] = ionizes
                if auto_optimize_interval_var.get():
                    current_folder = folder_var.get().strip()
                    if current_folder and os.path.isdir(current_folder):
                        update_recommended_interval_display(current_folder)
        finally:
            _updating_ionization_mode[0] = False

    ionizes_var_run.trace_add('write', lambda *args: update_ionization_mode())
    is_acid_var_run.trace_add('write', lambda *args: update_ionization_mode())
    is_base_var_run.trace_add('write', lambda *args: update_ionization_mode())
    update_ionization_mode()

    # Button frame anchored at bottom of controls column
    button_frame = tk.Frame(top_frame, bg=frame_color)
    # Stretch horizontally so inner content (start/stop) can be centered
    button_frame.grid(row=7, column=0, columnspan=1, sticky='ew', pady=(8,0))
    
    # Create primary action buttons (Start/Stop) with prominent styling
    def create_text_button(parent, text, bg_color, command=None, state='normal'):
        """Create a primary action button with filled background"""
        btn = tk.Button(
            parent,
            text=text,
            fg='white',
            bg=bg_color,
            font=('Segoe UI', 12, 'bold'),
            relief='raised',
            bd=2,
            cursor='hand2' if state == 'normal' else '',
            command=command,
            state=state,
            activebackground=bg_color,
            activeforeground='white',
            disabledforeground=disabled_fg_color,
            padx=16,
            pady=2
        )
        return btn
    
    # PMF browse buttons removed (auto-selection based on folder structure)

    # Single centered column for the main action buttons
    button_frame.grid_columnconfigure(0, weight=1)

    left_button_group = tk.Frame(button_frame, bg=frame_color)
    # Place start/stop buttons in the single centered column
    left_button_group.grid(row=0, column=0, pady=(0,4))

    start_button_run = create_text_button(left_button_group, 'Run calculation', success_color, state='normal')
    start_button_run.pack(side='left', padx=(0,10))
    
    stop_button_run = create_text_button(left_button_group, 'Stop calculation', danger_color, state='disabled')
    stop_button_run.pack(side='left', padx=(0,10))
    
    # Results display boxes for corrected LogPeff and LogBB
    results_frame = tk.Frame(top_frame, bg=frame_color)
    results_frame.grid(row=8, column=0, sticky='ew', padx=10, pady=(8,4))
    results_frame.grid_columnconfigure(0, weight=1)
    results_frame.grid_columnconfigure(1, weight=1)
    
    # LogPeff box
    logpeff_box = tk.LabelFrame(results_frame, text='Calculated LogPeff', font=('Segoe UI', 13, 'bold'), 
                                bg=card_bg, fg=label_color, relief='solid', borderwidth=2)
    logpeff_box.grid(row=0, column=0, sticky='ew', padx=(0,4), pady=0)
    logpeff_var = tk.StringVar(value='—')
    logpeff_display = tk.Label(logpeff_box, textvariable=logpeff_var, font=('Segoe UI', 18, 'bold'), 
                               fg='#D12F1D', bg=card_bg, justify='center', padx=10, pady=6)
    logpeff_display.pack(fill='both', expand=True)
    
    # LogBB box
    logbb_box = tk.LabelFrame(results_frame, text='Calculated LogBB', font=('Segoe UI', 13, 'bold'), 
                              bg=card_bg, fg=label_color, relief='solid', borderwidth=2)
    logbb_box.grid(row=0, column=1, sticky='ew', padx=(4,0), pady=0)
    logbb_var = tk.StringVar(value='—')
    logbb_display = tk.Label(logbb_box, textvariable=logbb_var, font=('Segoe UI', 18, 'bold'), 
                             fg="#D12F1D", bg=card_bg, justify='center', padx=10, pady=6)
    logbb_display.pack(fill='both', expand=True)

    # Log box frame with styling - added to right_column PanedWindow
    log_frame_run = tk.LabelFrame(right_column, text='Simulation Output', font=('Segoe UI', 11, 'bold'), fg=label_color, bg=frame_color, relief='solid', borderwidth=1)
    right_column.add(log_frame_run, minsize=140, stretch='always')
    log_frame_run.grid_rowconfigure(1, weight=1)
    log_frame_run.grid_columnconfigure(0, weight=1)
    log_frame_run.grid_columnconfigure(1, weight=0)
    
    # Toolbar for Simulation Output with easy Copy buttons
    log_toolbar = tk.Frame(log_frame_run, bg=frame_color)
    log_toolbar.grid(row=0, column=0, columnspan=2, sticky='ew', padx=6, pady=(3, 3))

    copy_btn = tk.Button(
        log_toolbar,
        text='📋 Copy Output',
        font=('Segoe UI', 9, 'bold'),
        bg='#e8f0fe',
        fg='#1a73e8',
        activebackground='#d2e3fc',
        activeforeground='#174ea6',
        relief='flat',
        bd=1,
        cursor='hand2',
        padx=8,
        pady=1
    )
    copy_btn.pack(side='left', padx=(0, 6))

    copy_sel_btn = tk.Button(
        log_toolbar,
        text='Copy Selection',
        font=('Segoe UI', 9),
        bg='#f1f3f4',
        fg=label_color,
        activebackground='#e8eaed',
        relief='flat',
        bd=1,
        cursor='hand2',
        padx=8,
        pady=1
    )
    copy_sel_btn.pack(side='left', padx=(0, 6))

    clear_log_btn = tk.Button(
        log_toolbar,
        text='Clear Output',
        font=('Segoe UI', 9),
        bg='#f1f3f4',
        fg='#5f6368',
        activebackground='#e8eaed',
        relief='flat',
        bd=1,
        cursor='hand2',
        padx=8,
        pady=1
    )
    clear_log_btn.pack(side='left')

    log_box_run = tk.Text(
        log_frame_run,
        width=1,
        height=1,
        bg='#fafafa',
        fg='#2c3e50',
        font=('Consolas', 10),
        relief='flat',
        borderwidth=0,
        highlightthickness=0,
        state='normal',
        wrap='word',
        padx=6,
        pady=4
    )
    log_v_scroll = ttk.Scrollbar(log_frame_run, orient='vertical', command=log_box_run.yview)
    log_box_run.configure(yscrollcommand=log_v_scroll.set)
    log_box_run.grid(row=1, column=0, sticky='nsew', padx=(4, 0), pady=4)
    log_v_scroll.grid(row=1, column=1, sticky='ns', padx=(0, 4), pady=4)
    
    def copy_to_system_clipboard(text):
        if not text:
            return False
        copied = False
        if sys.platform == 'win32':
            try:
                _copy_to_windows_clipboard(text.encode('utf-16-le') + b'\x00\x00', 13)  # CF_UNICODETEXT = 13
                copied = True
            except Exception:
                pass
        try:
            root_run.clipboard_clear()
            root_run.clipboard_append(text)
            root_run.update_idletasks()
            copied = True
        except Exception:
            pass
        return copied

    def _flash_copied_feedback(button_widget, message):
        orig_text = button_widget.cget('text')
        orig_fg = button_widget.cget('fg')
        button_widget.config(text=f'✓ {message}', fg='#137333')
        root_run.after(1500, lambda: button_widget.config(text=orig_text, fg=orig_fg))

    def copy_selection(event=None):
        """Copy selected text to clipboard (or all text if none selected)"""
        try:
            selected_text = log_box_run.get(tk.SEL_FIRST, tk.SEL_LAST)
        except tk.TclError:
            selected_text = ""
        if not selected_text:
            selected_text = log_box_run.get('1.0', tk.END).strip()
        if selected_text:
            copy_to_system_clipboard(selected_text)
            _flash_copied_feedback(copy_sel_btn, 'Copied!')
        return 'break'

    def copy_all_text(event=None):
        """Copy all text in the log box to clipboard"""
        all_text = log_box_run.get('1.0', tk.END).strip()
        if all_text:
            copy_to_system_clipboard(all_text)
            _flash_copied_feedback(copy_btn, 'Copied!')
        return 'break'

    def clear_log(event=None):
        log_box_run.delete('1.0', tk.END)

    def select_all(event=None):
        """Select all text in the log box"""
        log_box_run.tag_add(tk.SEL, '1.0', tk.END)
        log_box_run.mark_set(tk.INSERT, '1.0')
        log_box_run.see(tk.INSERT)
        return 'break'

    copy_btn.config(command=copy_all_text)
    copy_sel_btn.config(command=copy_selection)
    clear_log_btn.config(command=clear_log)

    # Right-click context menu for log box
    log_context_menu = tk.Menu(log_box_run, tearoff=0)
    log_context_menu.add_command(label='Copy Selection', command=copy_selection)
    log_context_menu.add_command(label='Copy All Output', command=copy_all_text)
    log_context_menu.add_separator()
    log_context_menu.add_command(label='Select All', command=select_all)
    log_context_menu.add_command(label='Clear Output', command=clear_log)

    def show_log_context_menu(event):
        try:
            has_sel = bool(log_box_run.tag_ranges(tk.SEL))
            if has_sel:
                log_context_menu.entryconfig('Copy Selection', state='normal')
            else:
                log_context_menu.entryconfig('Copy Selection', state='disabled')
            log_context_menu.tk_popup(event.x_root, event.y_root)
        finally:
            log_context_menu.grab_release()

    # Bind right-click and keyboard shortcuts (Windows, Linux, and macOS)
    log_box_run.bind('<Button-3>', show_log_context_menu)
    log_box_run.bind('<Control-c>', copy_selection)
    log_box_run.bind('<Control-C>', copy_selection)
    log_box_run.bind('<Control-Insert>', copy_selection)
    log_box_run.bind('<Control-a>', select_all)
    log_box_run.bind('<Control-A>', select_all)
    if sys.platform == 'darwin':
        log_box_run.bind('<Button-2>', show_log_context_menu)
        log_box_run.bind('<Control-Button-1>', show_log_context_menu)
        log_box_run.bind('<Command-c>', copy_selection)
        log_box_run.bind('<Command-C>', copy_selection)
        log_box_run.bind('<Command-a>', select_all)
        log_box_run.bind('<Command-A>', select_all)
    
    # Configure text tags for colored output
    log_box_run.tag_config('red', foreground='#E74C3C', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('green', foreground='#27AE60', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('blue', foreground='#2E86DE', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('cyan', foreground='#17A2B8', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('yellow', foreground='#F1C40F', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('orange', foreground='#E67E22', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('purple', foreground='#8E44AD', font=('Consolas', 10, 'bold'))
    log_box_run.tag_config('bold', font=('Consolas', 10, 'bold'))
    # Add special tag for LogBB highlighting with larger font
    log_box_run.tag_config('logbb_highlight', foreground='#C0392B', font=('Consolas', 12, 'bold'))

    # Plot frame with styling - added to right_column PanedWindow
    plot_container = tk.LabelFrame(right_column, text='Simulation Plots', font=('Segoe UI', 11, 'bold'), fg=label_color, bg=frame_color, relief='solid', borderwidth=1)
    right_column.add(plot_container, minsize=180, stretch='always')
    
    # Create a border frame to hold the canvas
    canvas_border_frame = tk.Frame(plot_container, bg='#d0d0d0', bd=1, relief='solid')
    canvas_border_frame.pack(side='top', fill='both', expand=True, padx=5, pady=5)
    
    plot_canvas = tk.Canvas(canvas_border_frame, bg='white', relief='flat', borderwidth=0, highlightthickness=0)
    v_scrollbar = tk.Scrollbar(canvas_border_frame, orient='vertical', command=plot_canvas.yview, bg=bg_color)
    h_scrollbar = tk.Scrollbar(canvas_border_frame, orient='horizontal', command=plot_canvas.xview, bg=bg_color)
    plot_canvas.configure(yscrollcommand=v_scrollbar.set, xscrollcommand=h_scrollbar.set)
    
    v_scrollbar.pack(side='right', fill='y')
    h_scrollbar.pack(side='bottom', fill='x')
    plot_canvas.pack(side='top', fill='both', expand=True)
    
    plot_frame_run = tk.Frame(plot_canvas, bg='white')
    plot_canvas.create_window((0, 0), window=plot_frame_run, anchor='nw')
    
    # Configure grid for centered content
    plot_frame_run.grid_columnconfigure(0, weight=1)
    plot_frame_run.grid_columnconfigure(1, weight=1)
    plot_frame_run.grid_rowconfigure(0, weight=1)
    
    def configure_scroll_region(event=None):
        plot_canvas.configure(scrollregion=plot_canvas.bbox('all'))
    
    plot_frame_run.bind('<Configure>', configure_scroll_region)
    
    # Mouse wheel scrolling support - responsive scrolling
    def _on_mousewheel(event):
        """Handle mouse wheel scrolling - vertical"""
        try:
            if event.delta:  # Windows
                direction = -1 if event.delta > 0 else 1
            else:  # Linux
                direction = -1 if event.num == 4 else 1
            plot_canvas.yview_scroll(direction * 3, 'units')
        except Exception:
            pass
    
    def _on_shift_mousewheel(event):
        """Handle shift+wheel scrolling - horizontal"""
        try:
            if event.delta:  # Windows
                direction = -1 if event.delta > 0 else 1
            else:  # Linux
                direction = -1 if event.num == 4 else 1
            plot_canvas.xview_scroll(direction * 3, 'units')
        except Exception:
            pass
    
    def _bind_scroll_events(widget):
        """Recursively bind scroll events to widget and all children"""
        widget.bind('<MouseWheel>', _on_mousewheel, add='+')
        widget.bind('<Shift-MouseWheel>', _on_shift_mousewheel, add='+')
        widget.bind('<Button-4>', _on_mousewheel, add='+')
        widget.bind('<Button-5>', _on_mousewheel, add='+')
        widget.bind('<Shift-Button-4>', _on_shift_mousewheel, add='+')
        widget.bind('<Shift-Button-5>', _on_shift_mousewheel, add='+')
        
        def on_enter(event):
            widget.focus_set()
        
        widget.bind('<Enter>', on_enter, add='+')
        
        # Recursively bind to all children
        for child in widget.winfo_children():
            _bind_scroll_events(child)
    
    # Bind scroll events to canvas and all its children
    _bind_scroll_events(plot_canvas)
    _bind_scroll_events(plot_frame_run)

    # Status bar with centered label (zero <Configure> overhead during maximize/restore)
    status_frame = tk.Frame(root_run, bg=primary_color)
    status_frame.grid(row=1, column=0, columnspan=2, sticky='ew', padx=20, pady=2)

    status_inner_label = tk.Label(
        status_frame,
        text='Status: Idle',
        font=('Segoe UI', 11, 'bold'),
        fg='white',
        bg=primary_color,
        anchor='center',
        pady=2
    )
    status_inner_label.pack(fill='x', expand=True)

    class StatusLabel:
        def config(self, text=None, bg=None, fg=None, **kwargs):
            if text is not None:
                status_inner_label.config(text=text)
            if bg is not None:
                status_inner_label.config(bg=bg)
                status_frame.config(bg=bg)
            elif text is not None:
                status_inner_label.config(bg=primary_color)
                status_frame.config(bg=primary_color)
            if fg is not None:
                status_inner_label.config(fg=fg)

    status_label_run = StatusLabel()

    # End program button below status bar
    def end_program():
        restore_and_close_run()
    
    end_button_frame = tk.Frame(root_run, bg=bg_color)
    end_button_frame.grid(row=2, column=0, columnspan=2, pady=(2, 6), sticky='ew')
    
    end_button_run = tk.Button(end_button_frame, text='End program', fg="#AF2617", bg=bg_color, font=('Segoe UI', 12, 'bold'), 
                               relief='flat', bd=0, cursor='hand2', command=end_program)
    end_button_run.pack(side='top')

    # Native resize grip in the bottom-right corner
    sizegrip = ttk.Sizegrip(end_button_frame)
    sizegrip.pack(side='right', anchor='se', padx=2, pady=2)

    _log_queue = queue.Queue()
    _ui_action_queue = queue.Queue()
    _main_thread_id = threading.get_ident()
    _log_flush_scheduled = [False]

    def _flush_log_queue():
        _log_flush_scheduled[0] = False
        _log_flush_job[0] = None
        if _closing[0]:
            return
        try:
            if not log_box_run.winfo_exists():
                return
        except Exception:
            return
        while True:
            try:
                fn = _ui_action_queue.get_nowait()
            except queue.Empty:
                break
            try:
                fn()
            except Exception:
                pass
        inserted = False
        for _ in range(250):
            try:
                msg, color, bold = _log_queue.get_nowait()
            except queue.Empty:
                break
            if bold and color:
                log_box_run.insert(tk.END, msg + '\n', color)
            elif bold:
                log_box_run.insert(tk.END, msg + '\n', 'bold')
            elif color:
                log_box_run.insert(tk.END, msg + '\n', color)
            else:
                log_box_run.insert(tk.END, msg + '\n')
            inserted = True
        if inserted:
            try:
                if root_run.state() != 'iconic':
                    log_box_run.see(tk.END)
            except Exception:
                pass
        worker_alive = bool(proc_holder_run.get('thread') and proc_holder_run['thread'].is_alive())
        if not _closing[0] and (not _log_queue.empty() or not _ui_action_queue.empty() or worker_alive) and not _log_flush_scheduled[0]:
            _log_flush_scheduled[0] = True
            try:
                _log_flush_job[0] = root_run.after(30, _flush_log_queue)
            except Exception:
                _log_flush_scheduled[0] = False

    def append_log_run(msg, color=None, bold=False):
        """Thread-safe batched log append to prevent event-queue flooding on restore/maximize"""
        if _closing[0]:
            return
        _log_queue.put((msg, color, bold))
        if threading.get_ident() == _main_thread_id and not _log_flush_scheduled[0]:
            _log_flush_scheduled[0] = True
            try:
                _log_flush_job[0] = root_run.after(25, _flush_log_queue)
            except Exception:
                _log_flush_scheduled[0] = False

    # Std redirect
    orig_stdout = sys.stdout
    orig_stderr = sys.stderr
    class StdRedirectorRun:
        def __init__(self, write_func, orig=None, prefix=''):
            self.write_func = write_func
            self.orig = orig
            self.prefix = prefix
            self._buffer = ''
        def write(self, s):
            if not s:
                return
            if self.orig:
                try:
                    self.orig.write(s)
                except Exception:
                    pass
            self._buffer += s
            while '\n' in self._buffer:
                line, self._buffer = self._buffer.split('\n', 1)
                try:
                    self.write_func(self.prefix + line)
                except Exception:
                    pass
        def flush(self):
            if self._buffer:
                try:
                    self.write_func(self.prefix + self._buffer)
                finally:
                    self._buffer = ''
            if self.orig:
                try:
                    self.orig.flush()
                except Exception:
                    pass
    sys.stdout = StdRedirectorRun(lambda m: append_log_run(m, 'red' if ('LogBB' in m or 'Peff' in m) else None), orig=orig_stdout)
    sys.stderr = StdRedirectorRun(lambda m: append_log_run(m), orig=orig_stderr, prefix='[ERR] ')

    proc_holder_run = {}

    def clear_run_outputs():
        """Reset logs and graphs before starting a new calculation (must run on main GUI thread)."""
        while not _log_queue.empty():
            try:
                _log_queue.get_nowait()
            except queue.Empty:
                break
        # Close previously embedded matplotlib figures
        current_figs = proc_holder_run.get('figures')
        if current_figs:
            for fig in current_figs:
                try:
                    fig.clf()
                    plt.close(fig)
                except Exception:
                    pass
            proc_holder_run['figures'] = []

        # Remove graph widgets from the canvas frame
        for child in plot_frame_run.winfo_children():
            try:
                child.destroy()
            except Exception:
                pass
        try:
            bbox = plot_canvas.bbox('all') or (0, 0, 0, 0)
            plot_canvas.configure(scrollregion=bbox)
        except Exception:
            pass

        # Clear the log text widget
        try:
            log_box_run.delete('1.0', tk.END)
        except Exception:
            pass

        # Reset result display boxes
        logpeff_var.set('—')
        logbb_var.set('—')

        # Clear the terminal/console window without spawning a blocking shell process
        try:
            if orig_stdout:
                orig_stdout.write('\033[2J\033[H')
                orig_stdout.flush()
        except Exception:
            pass

    def create_graph_context_menu(canvas_widget, figure, graph_name):
        """Create right-click context menu for graph"""
        menu = tk.Menu(canvas_widget, tearoff=0)
        
        def save_as_image():
            filetypes = [
                ('PNG files', '*.png'),
                ('PDF files', '*.pdf'),
                ('SVG files', '*.svg'),
                ('JPEG files', '*.jpg'),
                ('All files', '*.*')
            ]
            filepath = filedialog.asksaveasfilename(
                defaultextension='.png',
                filetypes=filetypes,
                initialfile=f'{graph_name}.png',
                title=f'Save {graph_name}'
            )
            if filepath:
                try:
                    figure.savefig(filepath, dpi=300, bbox_inches='tight')
                    append_log_run(f'Graph saved: {filepath}')
                except Exception as e:
                    append_log_run(f'Failed to save graph: {e}')
        
        def copy_to_clipboard():
            try:
                import io
                buf = io.BytesIO()
                figure.savefig(buf, format='png', dpi=150, bbox_inches='tight')
                buf.seek(0)
                img = Image.open(buf)
                
                # Copy to clipboard (Windows ctypes CF_DIB, macOS osascript, Linux xclip/wl-copy, with temp-file fallback)
                copied_win32 = False
                if sys.platform == 'win32':
                    try:
                        output = io.BytesIO()
                        img.convert('RGB').save(output, 'BMP')
                        data = output.getvalue()[14:]  # Remove 14-byte BMP file header for CF_DIB
                        output.close()
                        _copy_to_windows_clipboard(data, 8)  # CF_DIB = 8
                        append_log_run(f'{graph_name} copied to clipboard')
                        copied_win32 = True
                    except Exception:
                        copied_win32 = False
                if not copied_win32:
                    import tempfile
                    temp_path = os.path.join(tempfile.gettempdir(), f'{graph_name}_temp.png')
                    figure.savefig(temp_path, dpi=150, bbox_inches='tight')
                    copied_external = False
                    if sys.platform == 'darwin':
                        res_clip = subprocess.run(
                            ['osascript', '-e', f'set the clipboard to (read (POSIX file "{temp_path}") as «class PNGf»)'],
                            capture_output=True
                        )
                        copied_external = (res_clip.returncode == 0)
                    elif sys.platform.startswith('linux'):
                        for cmd in (
                            ['xclip', '-selection', 'clipboard', '-t', 'image/png', '-i', temp_path],
                            ['wl-copy', '--type', 'image/png']
                        ):
                            try:
                                if cmd[0] == 'wl-copy':
                                    with open(temp_path, 'rb') as f_png:
                                        res_clip = subprocess.run(cmd, stdin=f_png, capture_output=True)
                                else:
                                    res_clip = subprocess.run(cmd, capture_output=True)
                                if res_clip.returncode == 0:
                                    copied_external = True
                                    break
                            except FileNotFoundError:
                                continue
                    if copied_external:
                        append_log_run(f'{graph_name} copied to clipboard')
                    else:
                        append_log_run(f'{graph_name} saved to: {temp_path}')
            except Exception as e:
                append_log_run(f'Failed to copy graph: {e}')
        
        menu.add_command(label='Save as Image...', command=save_as_image)
        menu.add_command(label='Copy to Clipboard', command=copy_to_clipboard)
        
        def show_menu(event):
            menu.tk_popup(event.x_root, event.y_root)
        
        canvas_widget.bind('<Button-3>', show_menu)  # Right-click
        if sys.platform == 'darwin':
            canvas_widget.bind('<Button-2>', show_menu)
            canvas_widget.bind('<Control-Button-1>', show_menu)
        return menu

    def do_run():
        # Pre-check that run_simulation exists
        rs = globals().get('run_simulation')
        if not callable(rs):
            messagebox.showerror('Error', 'Internal function run_simulation not available. Please run smoke-test or restart the script.')
            append_log_run('ERROR: run_simulation not available in globals')
            return

        folder = folder_var.get().strip()
        if not folder:
            messagebox.showerror('Error', 'Select a simulation folder first')
            return
        
        # Check if temperature input is empty or invalid
        temp_input = temp_entry_var_run.get().strip()
        if not temp_input or temp_input == "0.00":
            messagebox.showwarning('Warning', 'Temperature field is empty. Please enter a temperature value in Kelvin.')
            return
        
        try:
            Tval = float(temp_input)
            if Tval < 200.0 or Tval > 1000.0:
                messagebox.showerror('Error', 'Temperature must be between 200 K and 1000 K')
                return
        except Exception:
            messagebox.showerror('Error', 'Temperature must be numeric')
            return

        interval_input = interval_size_var_run.get().strip()
        
        # Check if auto-optimize is enabled
        if auto_optimize_interval_var.get():
            precomputed = recommended_interval_points_run.get()
            if precomputed and precomputed > 0:
                interval_size_points = precomputed
            else:
                interval_size_points = 0  # Fallback: optimise during the run
        else:
            try:
                interval_size_points = int(float(interval_input))
                if interval_size_points <= 0:
                    raise ValueError('Interval size must be positive')
            except Exception:
                messagebox.showerror('Error', 'Interval size must be a positive integer (points).')
                return

            # Check manual interval against block count (< 5 blocks/window) and block length vs tau_z (G4.2)
            _probe_type, _probe_dir = _resolve_target_umbrella_folder(folder)
            if _probe_dir and os.path.isdir(_probe_dir):
                try:
                    _probe_entries = sorted(os.listdir(_probe_dir))
                    _probe_files = [
                        os.path.join(_probe_dir, f)
                        for f in _probe_entries
                        if f.lower().endswith('.xvg') and ('pullx' in f.lower() or 'umbrella' in f.lower())
                    ]
                    if _probe_files:
                        _t_probe, _z_probe = read_xvg_columns(_probe_files[0])
                        _dt_probe = detect_timestep_from_time(_t_probe)
                        _interval_warnings = []
                        if len(_z_probe) > 0:
                            _n_blocks = len(_z_probe) // interval_size_points
                            if _n_blocks < 5:
                                _interval_warnings.append(
                                    f"• Too few blocks per window: {interval_size_points} points gives only "
                                    f"{_n_blocks} block(s) for a {len(_z_probe)}-point trajectory (< 5 blocks/window)."
                                )
                        if _dt_probe and _dt_probe > 0 and len(_z_probe) >= 10:
                            _tau_probe, _ = calculate_tau_least_squares(_z_probe, _dt_probe)
                            if _tau_probe and _tau_probe > 0:
                                _block_ps = interval_size_points * _dt_probe
                                if _block_ps < BLOCK_TAU_RATIO_WARN * _tau_probe:
                                    _interval_warnings.append(
                                        f"• Block length too short vs τ_z: {_block_ps:.1f} ps < "
                                        f"{BLOCK_TAU_RATIO_WARN}× τ_z ({_tau_probe:.2f} ps; "
                                        f"ratio={_block_ps / _tau_probe:.1f}×)."
                                    )
                        if _interval_warnings:
                            response = messagebox.askquestion(
                                'Interval Size Warning',
                                f'Manual interval size ({interval_size_points} points) triggered convergence warnings:\n\n'
                                + '\n'.join(_interval_warnings)
                                + '\n\nEnable Auto-optimize or adjust the interval size for better statistics.\n\n'
                                'Do you want to continue anyway?',
                                icon='warning'
                            )
                            if response != 'yes':
                                return
                except Exception:
                    pass
        
        ionizes_significant = ionizes_var_run.get()
        pka = pka_var_run.get().strip() or None
        is_acid = is_acid_var_run.get() if ionizes_significant else False
        is_base = is_base_var_run.get() if ionizes_significant else False
        if not ionizes_significant:
            pka = None
        if ionizes_significant and (is_acid or is_base):
            try:
                ph_val = float(ph_var_run.get().strip())
                if not (np.isfinite(ph_val) and 0.0 <= ph_val <= 14.0):
                    raise ValueError
            except Exception:
                messagebox.showerror('Error', 'pH must be a number between 0 and 14.')
                return
        else:
            ph_val = DEFAULT_PH
        
        if not apply_logbb_regression():
            return

        regression_intercept = float(logbb_intercept_var.get().strip())
        regression_slope = float(logbb_slope_var.get().strip())

        pmf_ion = pmf_ionized_var_run.get().strip() or None
        pmf_neutral_auto = pmf_neutral_var_run.get().strip() or None

        def valid_auto_path(path):
            return bool(path) and path != '-' and not path.startswith('No ') and os.path.isfile(path)

        if ionizes_significant and (is_acid or is_base):
            pmf = pmf_ion if valid_auto_path(pmf_ion) else None
            pmf_neutral = pmf_neutral_auto if valid_auto_path(pmf_neutral_auto) else None
        else:
            pmf = pmf_neutral_auto if valid_auto_path(pmf_neutral_auto) else (pmf_ion if valid_auto_path(pmf_ion) else None)
            pmf_neutral = None

        if ionizes_significant and (is_acid or is_base):
            if not pmf:
                messagebox.showerror('Error', 'Auto PMF (ionized) not found in ionized subfolder (required).')
                return
            if not pmf_neutral:
                messagebox.showerror('Error', 'Auto PMF (neutral) not found in neutral subfolder (required for correction).')
                return
            if not pka:
                messagebox.showerror('Error', 'Enter a pKa value for acid/base correction (required).')
                return
        elif not pmf:
            messagebox.showerror('Error', 'No PMF file detected. Provide at least one PMF (neutral or ionized).')
            return
        
        umbrella_type, umbrella_folder = _resolve_target_umbrella_folder(folder)
        if not umbrella_folder:
            if ionizes_significant and (is_acid or is_base):
                messagebox.showerror('Error', 'Required subfolder not found: ionized/')
            else:
                messagebox.showerror('Error', 'No umbrella sampling folder found (checked ionized/, neutral/, and main folder).')
            return
        
        try:
            bulk_z_cutoff = float(bulk_z_cutoff_var_run.get().strip())
            if not np.isfinite(bulk_z_cutoff) or bulk_z_cutoff < 0:
                raise ValueError('Bulk Z cutoff must be a non-negative number')
        except Exception:
            messagebox.showerror('Error', 'Bulk Z cutoff (nm) must be a non-negative number.')
            return

        pmf_energy_unit = pmf_unit_var_run.get().strip() or 'Auto'
        symmetrized_half_bilayer = bool(half_bilayer_var_run.get())

        monitor_flag = True
        ionized_arg = umbrella_folder if umbrella_type == 'ionized' else None
        neutral_arg = umbrella_folder if umbrella_type in ('neutral', 'main') else None
        neutral_data_folder = os.path.join(folder, 'neutral')
        if not os.path.isdir(neutral_data_folder):
            neutral_data_folder = None
        opt_mode = optimize_mode_var.get().lower()

        clear_run_outputs()
        if pmf_neutral_auto and pmf_neutral_auto.startswith('No neutral'):
            append_log_run('Check your folder structure', color='red')
        status_label_run.config(text='Status: Running...', bg=success_color, fg='white')
        start_button_run.config(state='disabled')
        stop_button_run.config(state='normal')
        auto_optimize_check.config(state='disabled')
        optimize_mode_combo.config(state='disabled')

        stop_event = threading.Event()
        proc_holder_run['stop_event'] = stop_event

        def gui_logger(m=None, tag=None, bold=None):
            append_log_run(m if m is not None else "", color=tag, bold=bool(bold))

        def _finish_on_main_thread(res, err):
            if _closing[0]:
                return
            try:
                _flush_log_queue()
                if err is not None:
                    append_log_run(f'Runtime error: {err}')
                elif res is None:
                    append_log_run('Simulation did not produce results or was stopped')
                else:
                    # Populate LogPeff and LogBB boxes directly from returned numerical fields
                    lp_val = res.get('log_peff_corrected')
                    if lp_val is None:
                        lp_val = res.get('log_peff')
                    lb_val = res.get('logbb_corrected')
                    if lb_val is None:
                        lb_val = res.get('logbb')
                    logpeff_var.set(f"{lp_val:.4f}" if (lp_val is not None and np.isfinite(lp_val)) else '—')
                    logbb_var.set(f"{lb_val:.4f}" if (lb_val is not None and np.isfinite(lb_val)) else '—')
                    for child in plot_frame_run.winfo_children():
                        child.destroy()

                    graph_names = res.get('graph_names') or []
                    has_ionized_plots = any('Ionized' in gn for gn in graph_names)
                    row_map = {}
                    next_row = 0

                    for i, fig in enumerate(res['figs']):
                        canvas = FigureCanvasTkAgg(fig, master=plot_frame_run)
                        canvas.draw_idle()
                        widget = canvas.get_tk_widget()
                        graph_name = graph_names[i] if i < len(graph_names) else f'graph_{i+1}'

                        base_name = graph_name.split('_', 1)[1] if '_' in graph_name else graph_name
                        is_neutral = 'Neutral' in graph_name
                        is_ionized = 'Ionized' in graph_name

                        if is_ionized:
                            row = row_map.setdefault(base_name, next_row)
                            if row == next_row:
                                next_row += 1
                            col = 0
                        elif is_neutral:
                            row = row_map.get(base_name)
                            if row is None:
                                row = row_map.setdefault(base_name, next_row)
                                next_row += 1
                            col = 1 if has_ionized_plots else 0
                        else:
                            row = next_row
                            next_row += 1
                            col = 0

                        widget.grid(row=row, column=col, padx=10, pady=10, sticky='nsew')
                        create_graph_context_menu(widget, fig, graph_name)
                        _bind_scroll_events(widget)

                    proc_holder_run['figures'] = list(res['figs'])
                    plot_frame_run.update_idletasks()
                    plot_canvas.configure(scrollregion=plot_canvas.bbox('all'))

                    append_log_run('\n' + '='*60, color='cyan')
                    append_log_run('Calculation finished successfully.', color='cyan')
                    append_log_run('You can perform another calculation or close the program.', color='cyan')
                    append_log_run('='*60, color='cyan')

                    if res.get('neutral_D_fallback'):
                        messagebox.showwarning(
                            'Neutral D(z) fallback used',
                            'No usable neutral-form umbrella trajectories were found, so the CHARGED-form D(z) '
                            'profile was used for the neutral form.\n\n'
                            'The corrected Peff/LogBB assume D_n(z) = D_c(z) and should be treated as approximate. '
                            'Provide neutral umbrella (pullx) files in the neutral/ subfolder for a rigorous result.'
                        )
            finally:
                stop_event.set()
                start_button_run.config(state='normal')
                stop_button_run.config(state='disabled')
                auto_optimize_check.config(state='normal')
                if auto_optimize_interval_var.get():
                    optimize_mode_combo.config(state='readonly')
                status_label_run.config(text='Status: Idle', bg=primary_color, fg='white')

        def _compute_worker():
            res = None
            err = None
            try:
                if ionizes_significant and (is_acid or is_base):
                    res = rs(
                        folder,
                        Tval,
                        pmf_path=pmf,
                        pmf_neutral_path=pmf_neutral,
                        pKa=pka,
                        is_acid=is_acid,
                        is_base=is_base,
                        monitor=monitor_flag,
                        logger=gui_logger,
                        stop_event=stop_event,
                        ionized_folder=umbrella_folder,
                        neutral_folder=neutral_data_folder,
                        regression_intercept=regression_intercept,
                        regression_slope=regression_slope,
                        interval_size_points=interval_size_points,
                        optimize_mode=opt_mode,
                        pmf_energy_unit=pmf_energy_unit,
                        bulk_z_cutoff=bulk_z_cutoff,
                        symmetrized_half_bilayer=symmetrized_half_bilayer,
                        pH=ph_val
                    )
                else:
                    res = rs(
                        folder,
                        Tval,
                        pmf_path=pmf,
                        pmf_neutral_path=pmf_neutral,
                        pKa=pka,
                        is_acid=is_acid,
                        is_base=is_base,
                        monitor=monitor_flag,
                        logger=gui_logger,
                        stop_event=stop_event,
                        ionized_folder=ionized_arg,
                        neutral_folder=neutral_arg,
                        regression_intercept=regression_intercept,
                        regression_slope=regression_slope,
                        interval_size_points=interval_size_points,
                        optimize_mode=opt_mode,
                        pmf_energy_unit=pmf_energy_unit,
                        bulk_z_cutoff=bulk_z_cutoff,
                        symmetrized_half_bilayer=symmetrized_half_bilayer,
                        pH=ph_val
                    )
            except Exception as e:
                err = e
            _ui_action_queue.put(lambda r=res, ex=err: _finish_on_main_thread(r, ex))

        t = threading.Thread(target=_compute_worker, daemon=True)
        proc_holder_run['thread'] = t
        t.start()
        if not _closing[0] and not _log_flush_scheduled[0]:
            _log_flush_scheduled[0] = True
            try:
                _log_flush_job[0] = root_run.after(25, _flush_log_queue)
            except Exception:
                _log_flush_scheduled[0] = False

    def do_stop():
        se = proc_holder_run.get('stop_event')
        if se:
            append_log_run('Stop requested...')
            se.set()
            status_label_run.config(text='Status: Stopping...', bg='#E67E22', fg='white')
        else:
            append_log_run('No active run to stop')

    def restore_and_close_run():
        if _closing[0]:
            return
        _closing[0] = True
        _rec_req_id[0] += 1
        se = proc_holder_run.get('stop_event')
        if se:
            try:
                se.set()
            except Exception:
                pass
        for holder in (_log_flush_job, _calc_flash_job, _scroll_region_job, _resize_throttle_job, _sash_job):
            if holder[0] is not None:
                try:
                    root_run.after_cancel(holder[0])
                except Exception:
                    pass
                holder[0] = None
        _log_flush_scheduled[0] = False
        try:
            sys.stdout.flush()
            sys.stderr.flush()
        except Exception:
            pass
        sys.stdout = orig_stdout
        sys.stderr = orig_stderr
        try:
            root_run.quit()
        except Exception:
            pass
        try:
            root_run.destroy()
        except Exception:
            pass

    start_button_run.config(command=do_run)
    stop_button_run.config(command=do_stop)
    root_run.protocol("WM_DELETE_WINDOW", restore_and_close_run)
    _bind_controls_scroll_events(left_container)

    def _set_initial_sash():
        _sash_job[0] = None
        if _closing[0]:
            return
        try:
            root_run.update_idletasks()
            for _w in (
                root_run,
                main_paned,
                left_container,
                controls_canvas,
                top_frame,
                right_column,
                log_frame_run,
                log_box_run,
                plot_container,
                plot_canvas,
            ):
                _set_win32_class_bg(_w, '#fafafa')

            # Force Stage 0 (full 1-row layout) before measuring required left width
            _update_left_pane_responsive_layout(2000)
            root_run.update()
            total_w = main_paned.winfo_width()
            if total_w <= 1:
                total_w = init_width
            needed_left = top_frame.winfo_reqwidth() + controls_scrollbar.winfo_reqwidth() + 26
            sash_x = max(needed_left, int(total_w * 0.59))
            sash_x = min(sash_x, max(500, total_w - 340))

            right_h = right_column.winfo_height()
            if right_h > 200:
                right_column.sash_place(0, 0, max(160, int(right_h * 0.44)))
                root_run.update()

            main_paned.sash_place(0, sash_x, 0)
            root_run.update()
            canvas_w = max(120, controls_canvas.winfo_width())
            _last_controls_width[0] = canvas_w
            _update_left_pane_responsive_layout(canvas_w)
            controls_canvas.itemconfig(top_frame_window, width=canvas_w)
            controls_canvas.configure(scrollregion=controls_canvas.bbox('all'))
        except Exception:
            pass

    _sash_job[0] = root_run.after(20, _set_initial_sash)
    root_run.mainloop()

if __name__ == '__main__' and not args.smoke_test:
    start_run_window()
    sys.exit(0)