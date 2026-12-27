# Lean formalization: Zhou, Hexagon 2612.09480

A Lean 4 + Mathlib project for W. Zhou, *Third-order uniformity and primes in a fixed residue
class* ([Hexagon 2612.09480v1](https://hexagonmath.org/2612.09480v1)).

**What this is.** The main theorem is stated precisely in Lean. The self-contained finite,
algebraic and arithmetic parts of its proof are proved. Every proved result depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and
no custom axiom.

**What this is not.** It is not a proof of Theorem 1.1. `FixedClass.Theorem_1_1_pi` and
`FixedClass.Theorem_1_1_psi` are *propositions* (`Prop`), not theorems. Their proof in the paper
uses results that are not in Mathlib:

- Siegel–Walfisz and the classical Bombieri–Vinogradov theorem;
- the multiplicative large sieve;
- the Weil bound (character sums, Kloosterman sums) and Deligne's bound for `Kl₃`;
- Bettin–Chandee (trilinear Kloosterman fractions), Fouvry–Radziwiłł Corollary 1.1(iii),
  Maynard's Memoir (Lemmas 8.5, 8.6, 20.2, Proposition 8.3);
- Sections 4–12 of Li (Hexagon 2612.09014) and Sections 8–10 of Pouly (2612.08760);
- the asymptotic arguments of the paper itself (Propositions 2.1, 7.1, 8.4, 9.1, 10.1, the
  graph lemmas of Section 6 and the reductions of Section 11).

## Module map

| File | Paper | Proved content |
|---|---|---|
| `FixedClass/Statement.lean` | Theorem 1.1 | Definitions of `π(y;q,a)`, `ψ(y;q,a)`, the maximal errors and the sum over moduli; the statement (`π` and `ψ` forms); sanity checks (`π(y;1,a) = π(y)`, two values computed by the kernel, the maxima are finite). |
| `FixedClass/Column.lean` | §§2, 3, 5 | Complements of a column (`w = t v + D v^⊥/‖v‖²`, integral complements differ by multiples of `m v`); `det(t e + P u f, A e + B f)`; the cocycle `z_g = -D/(t X_g)` (3.3) and the phase identity (3.4); the boundary factorization of §5. |
| `FixedClass/LocalPhase.lean` | **Lemma 4.1** | The full lemma: for a prime `P > 3`, `C ≠ 0` and a nontrivial additive character, the cube average is at most `31/P` (`localCalculation`, and `localCalculation_eP` for `e_P`). Uses the Schwartz–Zippel lemma from Mathlib. |
| `FixedClass/QuadraticRoots.lean` | Lemmas 6.3, 8.1 | A monic quadratic modulo `r^k` has at most two root classes modulo `r^{⌈k/2⌉}`, for every prime `r` including `2`. |
| `FixedClass/Fourier.lean` | §7 | The `U²` identity and `‖f‖_{U²}⁴ = ∑|f̂|⁴`; the exact identity (7.1) for the mixed cube; the fixed-frequency identity and bound (7.2); the anticollision bound (7.3). |
| `FixedClass/Amplification.lean` | §9 | All exact identities and divisibility equivalences of the three squares: (9.2)–(9.6), `det(X₀,B) = a d`, the linear forms `L_{π,i}` and their determinant `ℓ d (k r' - k' r)`, and the facts used in the count of repeated directions. |
| `FixedClass/Partitions.lean` | §11 | The case analysis has no gaps: every product of 3–6 coordinates is handled by Section 11.2, test (i), (ii), (iii) or a central box; 7 or more coordinates cannot occur; the numerical hypotheses quoted from Maynard and Fouvry–Radziwiłł hold. |
| `FixedClass/Parameters.lean` | §§4–11, App. A, B | Every exponent inequality, in exact rational arithmetic; the last step of Proposition 8.4 (`bootstrap`); the five ratio inequalities of §9 (`ratio_bounds`). |
| `FixedClass/AppendixA.lean` | App. A | The integer computation: bit lengths `36, 67, 205, 680, 1968, 4890`, `D₆` of bit length `4879`, `A₁ < 2^4890`, checked by the kernel. |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib
version are pinned.

```sh
cd lean
lake exe cache get        # download compiled Mathlib
lake build
lake env lean AxiomCheck.lean
```

`AxiomCheck.lean` prints the axioms behind 65 main results. Each line must read
`[propext, Classical.choice, Quot.sound]` or a subset; `sorryAx` would mean an unproved step.
The GitHub Actions workflow `.github/workflows/lean.yml` runs the build and this check on every
push that touches `lean/`.

## What the formalization found

The exact identities of Sections 2–3, 5, 7 and 9, the case analysis of Section 11 and the
exponent bookkeeping all check out as stated. A few points differ slightly from the text:

- Lemma 4.1: the paper shows the clearing polynomial is nonzero by `B(1,1,1,1) = 1/5`, which
  needs `P > 5`. The numerator `N(1,1,1,1) = 2¹² · 3⁶` gives the lemma for every prime `P > 3`,
  with the explicit constant 31.
- Lemmas 6.3 and 8.1: the root-class count is proved by `f(x) - f(y) = (x - y)(x + y + b)`
  rather than by Lagrange interpolation. The statement is the same.
- Proposition 8.4: the four savings make the conclusion `‖F‖_{U³} ≪ X^{-1.65·10⁻⁵}` valid as
  long as the `X^{o(1)}` factor is at most `X^{3.75·10⁻⁷}` (`bootstrap_prop84`).
