# Zhou — *Third-order uniformity and primes in a fixed residue class*

W. Zhou, [Hexagon 2612.09480v1](https://hexagonmath.org/2612.09480v1), 27 December 2026, 27 pp.
License: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Claim (Theorem 1.1).** For fixed $a \neq 0$, $A > 0$ and $0 < \eta < 1/96\,000\,000$,

```math
\sum_{\substack{q \le x^{1/2+\eta} \\ (q,a)=1}} \max_{2 \le y \le x} \left| \pi(y;q,a) - \frac{\pi(y)}{\varphi(q)} \right| \ll_{a,A,\eta} \frac{x}{(\log x)^A},
```

and the same with $\psi(y;q,a) - y/\varphi(q)$; for example $\eta = 10^{-8}$.

**Status.** Unrefereed. The Hexagon record declares the text *primarily AI-generated* and
*human understanding: no parts*. The asymptotic claims have not been independently verified.
The Lean project in [`../../lean`](../../lean) formalizes selected parts of the proof (see the
main README); it does **not** verify Theorem 1.1.

## Files

| File | Content |
|---|---|
| `William-Zhou-Fixed-Class.pdf` | The 27-page paper, compiled from `Hexagon-Source.zip`. |
| `Hexagon-Source.zip` | The TeX source package (one file, `main.tex`). |
| `source/main.tex` | The same source, byte-identical to the file in the ZIP. |
| `Metadata.txt` | Title, MSC, keywords, abstract and AI declaration as submitted. |
| `Guide-zh.pdf` | A two-page proof guide in Chinese. |
| `drafts/Fixed-Class-draft-2026-12-26.pdf` | An earlier 29-page draft, superseded by v1. Kept for the record. |
| `verification/` | Finite checks and build records: `verify.py`, `projector.py` and their outputs, the pdfLaTeX build log, font list, a review note (`REVIEW.md`, in Chinese), and `sources.tsv` with versions and SHA-256 hashes of the cited Hexagon and arXiv papers. |
| `SHA256SUMS` | SHA-256 of every file in this folder except this README. |

## Reproducing the checks

From this folder (Python 3.10+, no third-party packages):

```sh
python3 verification/verify.py
python3 verification/projector.py
shasum -a 256 -c SHA256SUMS
```

`verification/rebuild.py` recompiles the PDF from the ZIP three times in an empty directory
and checks references and fonts; it needs pdfLaTeX and Poppler.

The Python checks test finite identities on sampled parameters. A `PASS` means only that the
listed assertions hold on those samples, not that the asymptotic estimates are proved.
