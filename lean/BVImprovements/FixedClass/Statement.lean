import Mathlib

/-!
# Theorem 1.1 of *Third-order uniformity and primes in a fixed residue class*

W. Zhou, Hexagon 2612.09480v1.  This file gives a precise Lean statement of the main
theorem, in the `π` form and in the `ψ` form, and checks that the definitions mean what the
paper means.

**The theorem is stated, not proved.**  `Theorem_1_1_pi` and `Theorem_1_1_psi` are
propositions (`Prop`), not theorems.  The proof in the paper rests on analytic results that
are not available in Mathlib (Siegel–Walfisz, the Bombieri–Vinogradov theorem, the large sieve,
the Weil and Deligne bounds, the theorems of Bettin–Chandee, Fouvry–Radziwiłł and Maynard,
and Sections 4–12 of Li's paper).  See `README.md` for what is and is not formalized.

All the lemmas in this file are proved.
-/

open Finset Real

namespace FixedClass

/-! ## Definitions -/

/-- `π(n; q, a)`: the number of primes `p ≤ n` with `p ≡ a (mod q)`. -/
def primeCountAP (n q : ℕ) (a : ℤ) : ℕ :=
  ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card

/-- `π(y; q, a)` for real `y`. -/
noncomputable def piAP (y : ℝ) (q : ℕ) (a : ℤ) : ℝ := primeCountAP ⌊y⌋₊ q a

/-- `π(y)` for real `y`. -/
noncomputable def piReal (y : ℝ) : ℝ := Nat.primeCounting ⌊y⌋₊

/-- `ψ(y; q, a) = ∑_{n ≤ y, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiAP (y : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ∑ n ∈ (range (⌊y⌋₊ + 1)).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD q]),
    ArithmeticFunction.vonMangoldt n

/-- The error `|π(y;q,a) - π(y)/φ(q)|`. -/
noncomputable def errPi (y : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  |piAP y q a - piReal y / q.totient|

/-- The error `|ψ(y;q,a) - y/φ(q)|`. -/
noncomputable def errPsi (y : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  |psiAP y q a - y / q.totient|

/-- `max_{2 ≤ y ≤ x} |π(y;q,a) - π(y)/φ(q)|` (a supremum; it is finite by `bddAbove_errPi`). -/
noncomputable def maxErrPi (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  sSup ((fun y => errPi y q a) '' Set.Icc 2 x)

/-- `max_{2 ≤ y ≤ x} |ψ(y;q,a) - y/φ(q)|`. -/
noncomputable def maxErrPsi (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  sSup ((fun y => errPsi y q a) '' Set.Icc 2 x)

/-- The moduli `1 ≤ q ≤ x^{1/2+η}` with `(q, a) = 1`. -/
noncomputable def moduli (η x : ℝ) (a : ℤ) : Finset ℕ :=
  {q ∈ Icc 1 ⌊x ^ ((1 : ℝ) / 2 + η)⌋₊ | Int.gcd q a = 1}

/-- The left side of (1.1), `π` form. -/
noncomputable def bvSumPi (η x : ℝ) (a : ℤ) : ℝ := ∑ q ∈ moduli η x a, maxErrPi x q a

/-- The left side of (1.1), `ψ` form. -/
noncomputable def bvSumPsi (η x : ℝ) (a : ℤ) : ℝ := ∑ q ∈ moduli η x a, maxErrPsi x q a

/-! ## The statement -/

/-- **Theorem 1.1** (`π` form), as stated in the paper: for fixed `a ≠ 0`, `A > 0` and
`0 < η < 1/96 000 000` there is a constant `C = C(a, A, η)` with
`∑_{q ≤ x^{1/2+η}, (q,a)=1} max_{2≤y≤x} |π(y;q,a) - π(y)/φ(q)| ≤ C x / (log x)^A`
for all `x ≥ 3`.  **Not proved here.** -/
def Theorem_1_1_pi : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ A : ℝ, 0 < A → ∀ η : ℝ, 0 < η → η < 1 / 96000000 →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → bvSumPi η x a ≤ C * x / Real.log x ^ A

/-- **Theorem 1.1** (`ψ` form).  **Not proved here.** -/
def Theorem_1_1_psi : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ A : ℝ, 0 < A → ∀ η : ℝ, 0 < η → η < 1 / 96000000 →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → bvSumPsi η x a ≤ C * x / Real.log x ^ A

/-- The special case `η = 10⁻⁸` named in the abstract is an instance of the statement. -/
theorem eta_example_admissible : (0 : ℝ) < 1 / 10 ^ 8 ∧ (1 : ℝ) / 10 ^ 8 < 1 / 96000000 := by
  norm_num

/-- The `π` form with `η = 10⁻⁸` follows from `Theorem_1_1_pi` (a proved implication). -/
theorem Theorem_1_1_pi_eta (h : Theorem_1_1_pi) (a : ℤ) (ha : a ≠ 0) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → bvSumPi (1 / 10 ^ 8) x a ≤ C * x / Real.log x ^ A :=
  h a ha A hA _ eta_example_admissible.1 eta_example_admissible.2

/-! ## Checks that the definitions mean what the paper means -/

/-- Membership in `moduli`. -/
theorem mem_moduli {η x : ℝ} {a : ℤ} {q : ℕ} :
    q ∈ moduli η x a ↔ 1 ≤ q ∧ q ≤ ⌊x ^ ((1 : ℝ) / 2 + η)⌋₊ ∧ Int.gcd q a = 1 := by
  simp [moduli, and_assoc]

/-- For `x ≥ 0`, `q ≤ ⌊x^{1/2+η}⌋` is the same as `q ≤ x^{1/2+η}`. -/
theorem le_floor_rpow_iff {η x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    q ≤ ⌊x ^ ((1 : ℝ) / 2 + η)⌋₊ ↔ (q : ℝ) ≤ x ^ ((1 : ℝ) / 2 + η) :=
  Nat.le_floor_iff (Real.rpow_nonneg hx _)

/-- `π(n; 1, a) = π(n)`: every integer lies in the class of `a` modulo `1`. -/
theorem primeCountAP_one (n : ℕ) (a : ℤ) : primeCountAP n 1 a = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, primeCountAP]
  congr 1
  apply Finset.filter_congr
  intro p _
  simp [Int.modEq_one]

/-- `π(y; 1, a) = π(y)`. -/
theorem piAP_one (y : ℝ) (a : ℤ) : piAP y 1 a = piReal y := by
  simp [piAP, piReal, primeCountAP_one]

/-- The primes `≡ 1 (mod 3)` up to `10` are `{7}`. -/
theorem primeCountAP_example₁ : primeCountAP 10 3 1 = 1 := by
  decide +kernel

/-- The primes `≡ -1 (mod 4)` up to `30` are `{3, 7, 11, 19, 23}`. -/
theorem primeCountAP_example₂ : primeCountAP 30 4 (-1) = 5 := by
  decide +kernel

theorem primeCountAP_le (n q : ℕ) (a : ℤ) : primeCountAP n q a ≤ n + 1 :=
  (card_filter_le _ _).trans (card_range _).le

theorem primeCounting_le_succ (n : ℕ) : Nat.primeCounting n ≤ n + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  exact (card_filter_le _ _).trans (card_range _).le

theorem div_totient_le {r : ℝ} (hr : 0 ≤ r) (q : ℕ) : r / (q.totient : ℝ) ≤ r := by
  rcases Nat.eq_zero_or_pos q.totient with h | h
  · simp [h, hr]
  · exact div_le_self hr (by exact_mod_cast h)

/-- A crude bound showing the errors are bounded on `[2, x]`. -/
theorem errPi_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (q : ℕ) (a : ℤ) :
    errPi y q a ≤ 2 * (x + 1) := by
  have hfl : (⌊y⌋₊ : ℝ) ≤ x := (Nat.floor_le hy).trans hyx
  have h1 : piAP y q a ≤ x + 1 := by
    have := primeCountAP_le ⌊y⌋₊ q a
    unfold piAP
    have : ((primeCountAP ⌊y⌋₊ q a : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h2 : piReal y ≤ x + 1 := by
    have := primeCounting_le_succ ⌊y⌋₊
    unfold piReal
    have : ((Nat.primeCounting ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h0 : 0 ≤ piAP y q a := by unfold piAP; positivity
  have h0' : 0 ≤ piReal y := by unfold piReal; positivity
  have h3 := div_totient_le h0' q
  have h4 : 0 ≤ piReal y / q.totient := by positivity
  unfold errPi
  rw [abs_le]
  constructor <;> linarith

theorem bddAbove_errPi (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y => errPi y q a) '' Set.Icc 2 x) := by
  refine ⟨2 * (x + 1), ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  exact errPi_le (by linarith) hyx q a

/-- The supremum in `maxErrPi` dominates every value: it is the maximum of the paper. -/
theorem errPi_le_maxErrPi {x y : ℝ} (hy : y ∈ Set.Icc 2 x) (q : ℕ) (a : ℤ) :
    errPi y q a ≤ maxErrPi x q a :=
  le_csSup (bddAbove_errPi x q a) ⟨y, hy, rfl⟩

theorem vonMangoldt_le_self (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (ArithmeticFunction.vonMangoldt_le_log).trans
      (Real.log_le_self (by exact_mod_cast hn.le))

theorem psiAP_nonneg (y : ℝ) (q : ℕ) (a : ℤ) : 0 ≤ psiAP y q a :=
  sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem psiAP_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (q : ℕ) (a : ℤ) :
    psiAP y q a ≤ (x + 1) * x := by
  have hfl : (⌊y⌋₊ : ℝ) ≤ x := (Nat.floor_le hy).trans hyx
  have hx : 0 ≤ x := hy.trans hyx
  calc psiAP y q a ≤ ∑ n ∈ range (⌊y⌋₊ + 1), ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _n ∈ range (⌊y⌋₊ + 1), x := by
        apply sum_le_sum
        intro n hn
        have hn' : (n : ℝ) ≤ ⌊y⌋₊ := by
          exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
        exact (vonMangoldt_le_self n).trans (hn'.trans hfl)
    _ = (⌊y⌋₊ + 1) * x := by simp
    _ ≤ (x + 1) * x := by gcongr

theorem errPsi_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (q : ℕ) (a : ℤ) :
    errPsi y q a ≤ (x + 1) * x + x := by
  have h1 := psiAP_le hy hyx q a
  have h0 := psiAP_nonneg y q a
  have h3 := div_totient_le hy q
  have h4 : 0 ≤ y / q.totient := by positivity
  unfold errPsi
  rw [abs_le]
  constructor <;> nlinarith

theorem bddAbove_errPsi (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y => errPsi y q a) '' Set.Icc 2 x) := by
  refine ⟨(x + 1) * x + x, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  exact errPsi_le (by linarith) hyx q a

theorem errPsi_le_maxErrPsi {x y : ℝ} (hy : y ∈ Set.Icc 2 x) (q : ℕ) (a : ℤ) :
    errPsi y q a ≤ maxErrPsi x q a :=
  le_csSup (bddAbove_errPsi x q a) ⟨y, hy, rfl⟩

/-- The maximal errors are nonnegative (for `x ≥ 2`). -/
theorem maxErrPi_nonneg {x : ℝ} (hx : 2 ≤ x) (q : ℕ) (a : ℤ) : 0 ≤ maxErrPi x q a :=
  (abs_nonneg _).trans (errPi_le_maxErrPi ⟨le_rfl, hx⟩ q a)

end FixedClass
