# Sources of the paper's appendices

`chinese-remainder-theorem-pairing 3.pdf` is built from the files here, so that the appendices can be
changed and the paper rebuilt.

| File | What it builds |
| --- | --- |
| `appendix_b.py` | Appendix B: the introduction and the full listing of `CRT.lean` (read from the repository). |
| `appendix_c.html` | Appendix C: the contributions to Mathlib. |
| `appendix_d.html` | Appendix D: where primes enter the ratio, Theorems 7 to 10, Corollary D1, with the figures inline as SVG. |
| `appendix_e.html` | Appendix E: adding the odd product, sum over product, and Goldbach's statement. |
| `build_paper.py` | Prints each appendix to PDF with Microsoft Edge and joins them after the main text. |

The first 12 pages, the main text, are taken from the current PDF; they have no separate source here.

To rebuild, from the repository root:

```powershell
python paper/build_paper.py
```

This writes `paper/build/paper.pdf` and prints where each appendix starts. Check it, then install it
over the paper with:

```powershell
python paper/build_paper.py --install
```

It needs Python 3.9 or later, PyMuPDF (`pip install pymupdf`) and Microsoft Edge (set the `EDGE`
environment variable if Edge is not in its usual place). Each appendix is printed on A4 pages, and
page numbers are added from page 13 on in the paper's footer style.

When a figure, table or theorem number changes in Appendix D, check the numbers that follow it in
Appendix E as well: the figures and tables are numbered through both.
