# Bombieri–Vinogradov Improvements

[![Lean](https://github.com/Evaristesgun/Bombieri-Vinogradov-Improvements/actions/workflows/lean.yml/badge.svg)](https://github.com/Evaristesgun/Bombieri-Vinogradov-Improvements/actions/workflows/lean.yml)

A community-maintained record of **AI-assisted work that claims to push the level of distribution of the primes past $x^{1/2}$** in Bombieri–Vinogradov-type mean value theorems. For each entry we record the exact statement, which simplifying assumptions it uses, its declared AI involvement and verification status, and how it depends on or corrects the other entries.

> [!WARNING]
> Every result listed here is an **unrefereed preprint** unless marked otherwise. Being listed is not an endorsement, and the maintainers have not verified any proof. The "AI involvement" and "human understanding" fields quote the authors' own declarations.

*Last updated: 27 December 2026 (UTC). Contributions welcome — see [Contributing](#contributing).*

## Contents

- [The problem](#the-problem)
- [Headline: fixed residue class, absolute values, all moduli](#headline-fixed-residue-class-absolute-values-all-moduli)
- [How the pieces fit together](#how-the-pieces-fit-together)
- [Formalization in Lean](#formalization-in-lean)
- [Withdrawn and superseded](#withdrawn-and-superseded)
- [Related AI-assisted results](#related-ai-assisted-results)
- [Pre-AI landmarks](#pre-ai-landmarks)
- [Candidates awaiting review](#candidates-awaiting-review)
- [Open directions](#open-directions)
- [Contributing](#contributing)
- [Files in this repository](#files-in-this-repository)
- [License](#license)

## The problem

For $(a,q)=1$ let $\pi(x;q,a)$ count the primes $p \le x$ with $p \equiv a \pmod q$.

**Bombieri–Vinogradov (1965).** For every $A>0$ there is $B=B(A)$ such that

```math
\sum_{q \le x^{1/2}(\log x)^{-B}} \; \max_{(a,q)=1} \left| \pi(x;q,a) - \frac{\pi(x)}{\varphi(q)} \right| \ll_A \frac{x}{(\log x)^A}.
```

The primes have *level of distribution* $\theta$ (in a given sense) if a bound like this holds with the sum running over $q \le x^{\theta-\varepsilon}$. On average, GRH gives the same $\theta = 1/2$, so any $\theta > 1/2$ goes "beyond GRH". The Elliott–Halberstam conjecture predicts that every $\theta < 1$ is admissible.

Every result past $1/2$ so far gives up at least one feature of the statement above. We tag entries by what they give up, and **levels should only be compared between entries with the same tags**:

| Tag | What is given up | Classical example |
|---|---|---|
| `residue:fixed` | one fixed $a \neq 0$ for every $q$, in place of the maximum over all $a$ | Bombieri–Friedlander–Iwaniec |
| `weights:factorable` | well-factorable weights on $q$ in place of absolute values | BFI ($4/7$), Maynard ($3/5$) |
| `moduli:restricted` | only some moduli: smooth, with a factor of convenient size, or a positive-density family | Zhang, Polymath, Maynard |
| `rate:weak` | an $o(\pi(x))$ or $(\log x)^{-c}$ saving in place of $(\log x)^{-A}$ for every $A$ | — |

The full statement (maximum over residue classes, absolute values, all moduli, saving $(\log x)^{-A}$) with $1/2$ replaced by $1/2+\delta$ is **still open**. No entry below claims it.

## Headline: fixed residue class, absolute values, all moduli

**Tags:** `residue:fixed` only.

The December 2026 papers below claim that for every fixed integer $a \neq 0$ and every $A>0$,

```math
\sum_{\substack{q \le x^{1/2+\eta} \\ (q,a)=1}} \; \max_{2 \le y \le x} \left| \pi(y;q,a) - \frac{\pi(y)}{\varphi(q)} \right| \ll_{a,A} \frac{x}{(\log x)^A},
```

with no restriction on how the moduli factor. The same bound is claimed for $\psi(y;q,a) - y/\varphi(q)$. Before this, results past $1/2$ with a fixed residue class and absolute values needed restricted moduli (for example, Maynard reached $11/21$ for moduli with a factor of convenient size).

| Level | Paper | Date | AI (declared) | Human understanding (declared) | Status |
|---|---|---|---|---|---|
| $1/2+\eta$, some $\eta>0$, not computed | B. Pouly, *Primes in a fixed residue class beyond the square root* — [Hexagon 2612.08760](https://hexagonmath.org/2612.08760v2) | v1 26 Dec 2026, v2 27 Dec 2026 | OpenAI Codex (GPT-6) | none | preprint; v2 is current |
| $1/2+2^{-2^{319}}$ | R. Li, *Bombieri–Vinogradov up to $1/2+2^{-2^{319}}$ with fixed residue classes* — [Hexagon 2612.09014](https://hexagonmath.org/2612.09014v1) | 27 Dec 2026 | Claude Opus 5.5 | some parts | preprint |
| $1/2+\eta$ for every $\eta<1/96\,000\,000$ (e.g. $1/2+10^{-8}$) | W. Zhou, *Third-order uniformity and primes in a fixed residue class* — [Hexagon 2612.09480](https://hexagonmath.org/2612.09480v1) | 27 Dec 2026 | OpenAI Codex (GPT-6.3 astra) | none | preprint; parts formalized in Lean ([below](#formalization-in-lean)) |

<details open>
<summary><b>Pouly — Hexagon 2612.08760</b></summary>

- **Claim.** Theorem 1.1: the display above for some absolute $\eta>0$, independent of $A$; $\eta$ is not computed. Constants may be ineffective because the proof uses Siegel–Walfisz.
- **Central estimate.** Theorem 1.2: a power saving for counting $uvn \equiv b \pmod q$ with arbitrary 1-bounded coefficients on $u$, $v$, $n$, when $uv$, $n$ and $q$ are all near $\sqrt{x}$, after the characters of small conductor are projected out.
- **Method, in the author's outline.** Duke–Friedlander–Iwaniec amplification, keeping one auxiliary prime common to both copies in the second Cauchy–Schwarz step. Three Cauchy–Schwarz steps leave four linear forms on one integer column. A rational change of basis and a shear reduce the resulting sum to a Gowers $U^7$ norm. The convolution in $uv$ is split into a model built from Ramanujan sums plus a remainder; the remainder's uniformity uses Pei's bilinear theorem, and the model's contribution is bounded with Bettin–Chandee.
- **Depends on.** Pei, [Hexagon 2612.08435](https://hexagonmath.org/2612.08435v1) (unrefereed; see below); Bettin–Chandee, *Trilinear forms with Kloosterman fractions* (Adv. Math. 2018); an AI-written manuscript on Type-I₃ estimates (see [Candidates](#candidates-awaiting-review)).
- **AI and verification (as declared).** OpenAI Codex (GPT-6) gave substantial help with the investigation, proofs, writing, literature search, programming and internal reviews. No part is claimed to have been checked and understood by a human. A Lean file (`Column.lean`, Lean 4.35.0) and a Python script check selected algebraic steps and exponent inequalities only, not the analytic estimates.
- **Versions.** v1, 26 pp., [Zenodo 10.5281/zenodo.25670775](https://doi.org/10.5281/zenodo.25670775), superseded. v2, 27 pp., [Zenodo 10.5281/zenodo.25676663](https://doi.org/10.5281/zenodo.25676663): corrects the multiplicity count in §2 following Li's Lemma 4.3; the author states the theorems are unchanged.
- **License.** CC BY 4.0.

</details>

<details open>
<summary><b>Li — Hexagon 2612.09014</b></summary>

- **Claim.** Theorem 1.1 with $\eta = 2^{-2^{319}}$, plus the version with $`\max_{2 \le y \le x}`$ and the $\psi$ version (remark after Theorem 1.1). Theorem 1.2 (the central estimate) holds with $\nu = 2^{7-2^{319}}$ when $\gamma = 1/5$.
- **What it adds to Pouly.** A complete account of Pouly's argument with every exponent tracked, and a correction to one counting step in the amplification (Lemma 4.3): if the direction of one linear form is prescribed after the third Cauchy–Schwarz step, one variable of the second copy is not determined, so the multiplicity is larger by a small power of the amplification length than stated. The author states the power saving is not affected.
- **Where the exponent comes from.** The induction on the order of the Gowers norm (§8) uses Pei's bilinear estimate at order $s = 7$. Pei's stated bound (Corollary C.1) would give $2^{-2^{1025}}$; Appendix A bounds the parameters more carefully to get $2^{-2^{319}}$, a figure set by the single factor $`A_5`$. The author states all other losses are polynomial and the exponent has not been optimized.
- **AI and verification (as declared).** Claude Opus 5.5 was used to check the proofs in Pouly and Pei, for numerical calculations, and to prepare the manuscript. The Hexagon record lists the text as primarily AI-generated, with some parts checked and understood by a human. No formalization.
- **License.** CC BY-SA 4.0.

</details>

<details open>
<summary><b>Zhou — Hexagon 2612.09480</b></summary>

- **Claim.** Theorem 1.1: the display above for every fixed $0<\eta<1/96\,000\,000$, with the constant depending on $a, A, \eta$; in particular $\eta=10^{-8}$. The maximum is over the endpoint $2\le y\le x$; no condition on the factorization of $q$; the same bound for $\psi(y;q,a)-y/\varphi(q)$. The constant is ineffective (Siegel–Walfisz).
- **What it changes, in the author's outline.** It keeps Pouly's amplification in Li's corrected form, including Li's free coefficient (Lemma 4.3). After the three Cauchy–Schwarz steps it expands in the coordinate of the complementary column parallel to $v$. The nonzero modes cancel at an auxiliary prime $P\approx Y^{1/5}$ (Lemma 4.1, Proposition 4.3). In the zero mode only the four original linear forms remain, bounded by a product of two $U^3$ norms (Proposition 2.1). This replaces the passage to eight forms and the $U^7$ norm. The $U^3$ uniformity of the convolution remainder is proved directly (Sections 6–8, a frequency-collision count in a bipartite graph) instead of through Pei's bilinear theorem.
- **Where the exponent comes from.** A $U^3$ saving $Y^{-c}$ with $c=1.6\cdot10^{-5}$ (Proposition 8.4) gives amplification length $L=Y^{c/32}$ and the restriction $\eta<c/(32\cdot 24\cdot 2)=1/96\,000\,000$.
- **Depends on.** Li, Hexagon 2612.09014 (amplification, convolution model, prime decomposition); Pouly, Hexagon 2612.08760 (prime decomposition); Bettin–Chandee (Section 10); Fouvry–Radziwiłł, Corollary 1.1(iii), and Maynard, Mem. AMS 306 (Section 11); the AI-written Type-I₃ manuscript (see [Candidates](#candidates-awaiting-review)) for composite moduli. Pei's bilinear theorem is used only in Appendix A, which gives the weaker $\eta=2^{-5000}$.
- **AI and verification (as declared).** Hexagon record: *primarily AI-generated text*; *human understanding: no parts*. Provenance: W. Zhou supplied the question and the papers of Li and Pouly; OpenAI Codex (GPT-6.3 astra) generated the arguments, exposition and finite checks and helped with the literature search; "the asymptotic claims have not been independently verified". Python scripts check finite identities on sampled parameters. A Lean 4 project checks the exact algebra, Lemma 4.1, the Fourier identities of Section 7, the case analysis of Section 11 and all exponent inequalities, but **not** the analytic estimates or Theorem 1.1 (see [Formalization in Lean](#formalization-in-lean)).
- **Versions.** v1, 27 Dec 2026, 27 pp. Source, PDF and checks in [`papers/zhou-2612.09480`](papers/zhou-2612.09480).
- **License.** CC BY 4.0.
- **Disclosure.** This entry was added by the repository maintainer, who is the author.

</details>

<details open>
<summary><b>Shared input: Pei — Hexagon 2612.08435</b></summary>

Z. Pei, *Higher Gowers uniformity of the primes with power savings*, [Hexagon 2612.08435](https://hexagonmath.org/2612.08435v1), 26 Dec 2026, 73 pp. Both headline papers use its bilinear estimate (Theorem 1.2), and Li's explicit exponent depends on the parameters in its Appendix C. Declared: mix of human-written and AI-generated text; ChatGPT and Codex used to develop and check arguments and draft the manuscript; some parts checked and understood by a human. **An error here would affect both headline entries.**

</details>

## How the pieces fit together

```mermaid
graph TD
  PEI["Pei: Higher Gowers uniformity<br/>Hexagon 2612.08435 · 26 Dec"]
  BC["Bettin–Chandee 2018<br/>trilinear Kloosterman fractions"]
  T3["Claude Opus 5.5: Type-I3 estimates<br/>manuscript, no public link yet"]
  KF["Pouly: Kloosterman fractions with a moving numerator<br/>Zenodo 25498253"]
  W["Li: level 0.50025 · WITHDRAWN<br/>Hexagon 2612.05578 · 21 Dec"]
  P1["Pouly v1: level 1/2 + η<br/>Hexagon 2612.08760v1 · 26 Dec"]
  LI["Li: level 1/2 + 2^(-2^319)<br/>Hexagon 2612.09014 · 27 Dec"]
  P2["Pouly v2: §2 count corrected<br/>27 Dec"]
  ZH["Zhou: level 1/2 + η, η < 1/96 000 000<br/>Hexagon 2612.09480 · 27 Dec"]
  KF -.->|"hypothesis not established<br/>for products of primes"| W
  PEI --> P1
  BC --> P1
  T3 -->|"composite moduli"| P1
  P1 --> LI
  PEI -->|"order-7 bilinear estimate<br/>sets the exponent"| LI
  LI -->|"Lemma 4.3"| P2
  LI -->|"amplification, model,<br/>prime decomposition"| ZH
  P1 -->|"prime decomposition"| ZH
  BC --> ZH
  T3 -->|"composite moduli"| ZH
  PEI -.->|"Appendix A only"| ZH
```

Solid arrows mean "is used by". The dashed arrow from the Kloosterman-fraction paper records why the earlier 0.50025 claim was withdrawn (see below); the dashed arrow into Zhou marks an input used only in an appendix.

## Formalization in Lean

The folder [`lean/`](lean) is a Lean 4 + Mathlib project for Zhou (Hexagon 2612.09480). Every
proved result depends only on Lean's standard axioms. There is no `sorry` and no custom axiom.
[`lean/AxiomCheck.lean`](lean/AxiomCheck.lean) prints the axioms behind 65 main results, and the
[GitHub Actions workflow](.github/workflows/lean.yml) runs the build and that check.

> [!IMPORTANT]
> **Theorem 1.1 is stated in Lean, not proved.** Its proof needs results that Mathlib does not
> have: Siegel–Walfisz, Bombieri–Vinogradov, the large sieve, the Weil and Deligne bounds, the
> theorems of Bettin–Chandee, Fouvry–Radziwiłł and Maynard, Sections 4–12 of Li's paper, and
> the paper's own asymptotic arguments. The formalization checks the parts of the proof that can
> be checked in isolation. It is not evidence that the main theorem is true.

| Part of the paper | Status in Lean |
|---|---|
| Theorem 1.1 (`π` and `ψ` forms) | stated precisely (`FixedClass.Theorem_1_1_pi`, `_psi`); not proved |
| §§2–3, 5: complements, change of basis, cocycle (3.3), phase identity (3.4), boundary factorization | proved |
| **Lemma 4.1** (local calculation) | **proved in full**: average `≤ 31/P` for every prime `P > 3` |
| Lemmas 6.3, 8.1: root classes of a monic quadratic modulo `r^k` | proved |
| §7: `U²` identity, identity (7.1), fixed-frequency identity and bound (7.2), anticollision (7.3) | proved |
| §9: every exact identity and divisibility equivalence of the amplification | proved |
| §11: the case analysis of the prime decomposition has no gaps; numerical hypotheses of the cited results | proved |
| All exponent inequalities of §§4–11, the last step of Prop. 8.4, the ratio bounds of §9 | proved |
| Appendix A: the integer computation (`A₁ < 2^4890`) | checked by the kernel |
| Propositions 2.1 (incl. the two-`U³` bound (5.4)), 4.3, 7.1, 8.4, 9.1, 10.1; Lemmas 3.1, 4.2, 6.1–6.4, 8.2; the Weil step of Lemma 8.1; the reductions of Section 11 | not formalized |

No error was found in the parts that were checked. Details, the module map and build
instructions are in [`lean/README.md`](lean/README.md).

## Withdrawn and superseded

Entries are never deleted. When a claim is withdrawn or corrected, it moves here with the reason.

| Claim | Paper | Date | What happened |
|---|---|---|---|
| level $0.50025$, fixed residue, all moduli | R. Li, *Bombieri–Vinogradov up to 0.50025 with fixed residue classes* — [Hexagon 2612.05578](https://hexagonmath.org/2612.05578v1) | 21 Dec 2026 | Withdrawn by the author, who stated that Pouly's result cannot be applied there. Pouly (2612.08760, §1) explains that its central step used an estimate from [Zenodo 25498253](https://doi.org/10.5281/zenodo.25498253) without establishing that estimate's hypothesis for products of primes. Declared: its Type-I₃ estimate was generated by Claude Opus 5.5. |
| Pouly v1 | [Hexagon 2612.08760v1](https://hexagonmath.org/2612.08760v1) | 26 Dec 2026 | Superseded by v2 (multiplicity count in §2, after Li's Lemma 4.3). The author states the theorems are unchanged. |

## Related AI-assisted results

These results pass $1/2$ (or approach it) while giving up more than the headline entries do, so their levels do not compare directly with the headline.

| Level | Tags / statement type | Paper | AI (declared) | Notes |
|---|---|---|---|---|
| $10/19$ | `residue:fixed`, `moduli:restricted` ($x^\eta$-smooth moduli) | W. Myung, *Primes in arithmetic progressions to large moduli beyond 21/40 (fixed residue) and beyond 1/2 with uniform residue classes*, v1.0.1 — [GitHub](https://github.com/wmyung/primes-in-ap-large-moduli), [Zenodo 10.5281/zenodo.24753126](https://doi.org/10.5281/zenodo.24753126) | Gemini / Antigravity; review passes by Codex and Claude | Constants depend on $a$. Part I relies on an unrefereed input (Pascadi, arXiv 2505.00653). The Lean code checks exponent arithmetic only. |
| $0.501$ | uniform residues, `moduli:restricted` (smooth) | same paper, Theorem 1.6 | same | |
| $0.50001$; $0.500225$ | uniform residues, `moduli:restricted` (a family of lower density above 43%; at $0.500225$, above $1/2700$) | B. Pouly, *Primes in arbitrary residue classes for more than two fifths of the moduli just beyond the square root* — [Zenodo 10.5281/zenodo.25459712](https://doi.org/10.5281/zenodo.25459712) | not stated on the record (to check) | The author notes that prime moduli beyond $1/2$ are not treated. |
| $10/19$ (any weights) up to $872/1433$ (quintilinear) | moduli $`q_1 q_2 \cdots`$ with multilinear weights | R. Li, *Primes in arithmetic progressions to large moduli with multilinear weights* — [Hexagon 2612.01824](https://hexagonmath.org/2612.01824v1), [arXiv 2611.29075](https://arxiv.org/abs/2611.29075) | Claude Fable 5.2, Claude Opus 5.5, ChatGPT 6 / 6.2 Astra; all parts checked by a human | The arXiv v1 abstract lists different exponents (e.g. $8/15$, $3614/6353$); the Hexagon v1 is later. |
| moduli up to $`\sqrt{x} \exp((\log x)^{9/10-\eta})`$ | `residue:fixed`, `rate:weak` ($o(\pi(x))$), all moduli | B. Pouly, *Prime counts in a fixed residue class and the factorization of the quotient* — [Zenodo 10.5281/zenodo.25522634](https://doi.org/10.5281/zenodo.25522634) | not stated on the record (to check) | A precursor: no power of $x$ past $1/2$. |
| almost all $q \le x^{1-\varepsilon}$ | `residue:fixed`, exceptional-set form, saving $(\log x)^{-1/2+\varepsilon}$ | C. Karalis, R. Cleveland, *One residue class for almost all moduli up to $x^{1-\varepsilon}$, and the prime factors of $N-p$*, v2 — [Zenodo 10.5281/zenodo.24891561](https://doi.org/10.5281/zenodo.24891561) | not stated on the record (to check) | A different kind of statement: it counts exceptional moduli rather than summing absolute errors. It relies on a bilinear estimate from another paper by the same authors. |

## Pre-AI landmarks

For context only. These are the human-written results the entries above are measured against.

| Year | Level | Tags | Result |
|---|---|---|---|
| 1965 | $1/2$ | — | E. Bombieri; A. I. Vinogradov |
| 1983 | $9/17$ | `residue:fixed`, `weights:factorable` | Fouvry–Iwaniec, Acta Arith. 42 |
| 1986 | $4/7$ | `residue:fixed`, `weights:factorable` | Bombieri–Friedlander–Iwaniec, Acta Math. 156 |
| 2014 | $1/2 + 1/584$ | `moduli:restricted` (smooth, squarefree) | Y. Zhang, Ann. of Math. 179 |
| 2014 | $1/2 + 7/300$ | `moduli:restricted` (smooth, squarefree) | D.H.J. Polymath, Algebra Number Theory 8 |
| 2023 | $1/2 + 1/40$ | `moduli:restricted` (smooth, squarefree) | J. Stadlmann, [arXiv 2309.00425](https://arxiv.org/abs/2309.00425) |
| 2020 (publ. 2025) | $11/21$ | `residue:fixed`, `moduli:restricted` (factor of convenient size) | J. Maynard, Primes in arithmetic progressions to large moduli I, Mem. AMS 306 |
| 2020 (publ. 2025) | $3/5$ | `residue:fixed`, `weights:factorable` (triply) | J. Maynard, … II, Mem. AMS 306 |
| 2023 | $66/107$ ($5/8$ assuming Selberg's eigenvalue conjecture) | `residue:fixed`, `weights:factorable` (triply) | J. D. Lichtman, [arXiv 2309.08522](https://arxiv.org/abs/2309.08522) |
| 2025 | $5/8$ | `residue:fixed`, `weights:factorable` (triply) | A. Pascadi, [arXiv 2505.00653](https://arxiv.org/abs/2505.00653) |

## Candidates awaiting review

Items we know of but have not yet checked against the [inclusion criteria](#what-qualifies). Help is welcome.

- **Claude Opus 5.5, *Type-I₃ estimates for general moduli beyond $x^{1/2}$ with a fixed residue class* (2026).** An AI-written manuscript cited by Pouly (for the treatment of composite moduli), Li and Zhou. Pouly describes it as hosted by Runbo Li. Zhou's bibliography gives the link <https://runbolicarey.com/assets/ai4math/Claude_I3.pdf> (not yet checked here).
- **OpenAI, the companion to *Improved short gaps between primes* (2026).** arXiv 2612.03693 cites it as reporting distribution exponents $21/40$ for primes and $5253/10000$ for a minorant on structured moduli (its Corollary 2.19 and Proposition 2.22). To check: is any of these new, and for which moduli?

## Open directions

- **A reasonable $\eta$.** Per Li, the size $2^{-2^{319}}$ comes entirely from Pei's bilinear estimate at Gowers order 7; every other loss is polynomial. A better explicit saving at order 7, or an argument that needs a lower order, improves the level directly. Zhou (2612.09480) claims such a lower-order argument, at order 3, with $\eta<1/96\,000\,000$; its Propositions 2.1, 7.1, 8.4 and 9.1 are the places to check first.
- **Independent checking.** Neither headline paper nor Pei's paper declares a fully human-checked proof. Section-by-section reviews (filed as issues, with page and line numbers) are among the most useful contributions.
- **Uniform residue classes for all moduli.** The original Bombieri–Vinogradov statement with $1/2+\delta$ remains open.
- **Formalization.** The Lean project in [`lean/`](lean) proves the finite and algebraic parts of Zhou's argument (above). The analytic estimates remain. Lean projects on the classical theorem, such as [FLDutchmann/lean-bombieri-vinogradov](https://github.com/FLDutchmann/lean-bombieri-vinogradov) and [kimihiro64/bombieri-vinogradov](https://github.com/kimihiro64/bombieri-vinogradov), could be a starting point for the inputs (see their READMEs for status).

## Contributing

Pull requests and issues are welcome: new entries, corrections, status changes (new versions, withdrawals, refereed publication), and reviews of the listed proofs.

### What qualifies

An entry belongs in the main tables if it meets all three:

1. **It is public**: arXiv, Hexagon, Zenodo, HAL, a journal, or a public repository.
2. **It claims a level past $1/2$**: a Bombieri–Vinogradov-type mean value theorem for the primes, $\Lambda$, or a prime-detecting minorant at some level $\theta > 1/2$; or a new explicit value of such a level; or a correction or withdrawal of a listed claim.
3. **The authors declare AI assistance**, to any degree.

Close relatives that don't meet item 2 can go under [Related](#related-ai-assisted-results). Human-only papers go under [Pre-AI landmarks](#pre-ai-landmarks) only if they are landmarks.

### Ground rules

- **State the theorem as the paper states it.** Don't round levels, and don't merge statements with different tags.
- **Quote declarations in the authors' terms.** "Some parts understood by a human" is not "verified".
- **Report problems with a precise location.** Open an issue citing the paper, version, and page or equation number.
- **Link rather than upload.** Commit a PDF only if its license allows redistribution (e.g. CC BY 4.0 or CC BY-SA 4.0), and name the version and the license next to it.

### Entry template

Add one row to the right table and a details block like this:

```markdown
<details>
<summary><b>Author — ID</b></summary>

- **Claim.** Level; residue class (fixed / uniform); weights (absolute / well-factorable / …); moduli (all / restricted, and how); saving.
- **Tags.** `residue:` · `weights:` · `moduli:` · `rate:`
- **Depends on.** Especially unrefereed inputs.
- **AI and verification (as declared).** Tools; human understanding; what any formal or computer checks do and don't cover.
- **Versions.** Dates, IDs, what changed.
- **License.**

</details>
```

## Files in this repository

| Path | Content |
|---|---|
| [`papers/zhou-2612.09480/`](papers/zhou-2612.09480) | Zhou's paper: PDF, TeX source, Hexagon source package, metadata, a Chinese proof guide, an earlier draft, Python checks and build records. |
| [`references/`](references) | Li (Hexagon 2612.09014v1, CC BY-SA 4.0) and Pouly (Hexagon 2612.08760v1, CC BY 4.0), unmodified. |
| [`lean/`](lean) | The Lean 4 formalization described [above](#formalization-in-lean). |

## License

The text and the Lean code of this repository are under the [MIT License](LICENSE). The listed papers keep their own licenses: Zhou and Pouly CC BY 4.0, Li CC BY-SA 4.0.
