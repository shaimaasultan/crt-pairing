"""Rebuild `chinese-remainder-theorem-pairing 3.pdf` from the sources in this folder.

The paper's first 12 pages (the main text) are taken from the current PDF; they have
no separate source here. The appendices are rebuilt:

* Appendix B from `CRT.lean`, by `appendix_b.py` (the full listing of the Lean file);
* Appendices C, D and E from `appendix_c.html`, `appendix_d.html` and `appendix_e.html`.

Each is printed to PDF with Microsoft Edge (headless), the pages are joined with
PyMuPDF, and page numbers are added from page 13 on, in the paper's footer style.

Usage, from the repository root:

    python paper/build_paper.py                   # writes paper/build/paper.pdf
    python paper/build_paper.py --install         # also replaces the paper PDF

Needs Python 3.9+, PyMuPDF (`pip install pymupdf`) and Microsoft Edge. Set the
environment variable EDGE to Edge's path if it is not in the usual place.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

import fitz  # PyMuPDF

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = ROOT / "chinese-remainder-theorem-pairing 3.pdf"
BUILD = HERE / "build"
FRONT_PAGES = 12  # the main text, kept from the current PDF
EDGE_PATHS = [
    os.environ.get("EDGE", ""),
    r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
    r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
    "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
    "microsoft-edge",
]
# The footer: grey Liberation Serif, 9.495 pt, centred, as in the rest of the paper.
NUM_SIZE, NUM_X, NUM_Y, NUM_GREY = 9.495, 297.48, 810.75, (0.4, 0.4, 0.4)


def edge() -> str:
    for p in EDGE_PATHS:
        if p and (Path(p).exists() or shutil.which(p)):
            return p
    sys.exit("Microsoft Edge not found; set the EDGE environment variable to its path.")


def print_pdf(html: Path, pdf: Path) -> fitz.Document:
    """Print an HTML file to PDF with headless Edge and open the result."""
    pdf.unlink(missing_ok=True)
    subprocess.run([edge(), "--headless", "--disable-gpu", "--no-pdf-header-footer",
                    f"--print-to-pdf={pdf}", html.resolve().as_uri()],
                   check=True, capture_output=True)
    doc = fitz.open(pdf)
    for page in doc:
        w, h = round(page.rect.width), round(page.rect.height)
        if (w, h) != (595, 842):
            sys.exit(f"{html.name}: page is {w}x{h} pt, not A4; check its @page rule.")
    return doc


def build(install: bool) -> Path:
    BUILD.mkdir(exist_ok=True)
    src = fitz.open(PAPER)

    appendix_b = BUILD / "appendix_b.html"
    subprocess.run([sys.executable, str(HERE / "appendix_b.py"), str(ROOT / "CRT.lean"),
                    str(appendix_b)], check=True)
    parts = [("B", appendix_b)] + [(k, HERE / f"appendix_{k.lower()}.html") for k in "CDE"]

    out = fitz.open()
    out.insert_pdf(src, from_page=0, to_page=FRONT_PAGES - 1)
    starts = {}
    for name, html in parts:
        starts[name] = len(out) + 1
        out.insert_pdf(print_pdf(html, BUILD / f"appendix_{name.lower()}.pdf"))

    font_xref = next(x for x, _, _, n, *_ in src[0].get_fonts()
                     if n.split("+")[-1] == "LiberationSerif")
    font_buffer = src.extract_font(font_xref)[3]
    font = fitz.Font(fontbuffer=font_buffer)
    for i in range(FRONT_PAGES, len(out)):
        page, text = out[i], str(i + 1)
        page.insert_font(fontname="FPN", fontbuffer=font_buffer)
        page.insert_text((NUM_X - font.text_length(text, fontsize=NUM_SIZE) / 2, NUM_Y),
                         text, fontname="FPN", fontsize=NUM_SIZE, color=NUM_GREY)

    target = BUILD / "paper.pdf"
    out.save(target, garbage=3, deflate=True)
    print(f"{len(out)} pages: " + ", ".join(f"Appendix {k} from page {v}"
                                            for k, v in starts.items()))
    print(f"written to {target}")
    if install:
        src.close()
        shutil.copyfile(target, PAPER)
        print(f"installed as {PAPER.name}")
    return target


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--install", action="store_true",
                    help="replace the paper PDF in the repository root with the result")
    build(ap.parse_args().install)
