import Mathlib

/-!
# The exponent bookkeeping of the paper

W. Zhou, Hexagon 2612.09480v1.  Every numerical inequality between exponents used in
Sections 4–11 and Appendix A is checked here in exact rational arithmetic.  Statements are
written in terms of base-`Y` (or base-`X`, base-`L`, base-`x`) logarithms of the quantities in
the paper, so that `Y^a ≤ Y^b` becomes `a ≤ b`.  The `o(1)` in exponents of the paper is not
part of these statements; where an inequality is strict the margin absorbs it.

Besides pure arithmetic, three short deductions are proved:

* `bootstrap`: the last step of the proof of Proposition 8.4 (from the inequality for `B⁸`
  to `B ≪ X^{-1.65·10⁻⁵}`);
* `ratio_bounds`: the five inequalities between `S = M/Y`, `T = Q/Y`, `U₀ = max(1, S/T)` and
  `E` used to normalize the three squares in Section 9;
* `min_le_rpow`: `min(1, z) ≤ z^{1/4}` (Lemma 8.2), and `a ≤ 3 ⌊a/2⌋` for `a ≥ 2` (Lemma 8.1).
-/

namespace FixedClass.Params

/-! ## Section 5 (Proposition 2.1): the boundary and the nonzero modes -/

/-- `α = 95 · 10⁻⁶`. -/
def α : ℚ := 95 / 10 ^ 6

/-- Base-`Y` logarithm of the largest admissible `H₁`. -/
def h₁ : ℚ := 8 / 10 ^ 6

/-- The three error terms of Section 5, as powers of `Y` over `Y²`: `H₁⁹ Y^{-α}`,
`H⁴ Y^{-α}` (with `H = H₁²`) and `H₁^{16} Y^{2α - 1/2560}` all save more than `2 · 10⁻⁵`.
The least saving is `23 · 10⁻⁶` (`verification/checks.txt`). -/
theorem sec5_errors :
    9 * h₁ - α = -23 / 10 ^ 6 ∧ 4 * (2 * h₁) - α = -31 / 10 ^ 6 ∧
      16 * h₁ + 2 * α - 1 / 2560 = -72625 / 10 ^ 9 ∧
      9 * h₁ - α < -2 / 10 ^ 5 ∧ 4 * (2 * h₁) - α < -2 / 10 ^ 5 ∧
      16 * h₁ + 2 * α - 1 / 2560 < -2 / 10 ^ 5 := by
  norm_num [h₁, α]

/-- `K = ⌈Y^{2α}⌉ ≤ Y^{1/100}`, so Proposition 4.3 applies to every Fejér frequency, and
`P^{-1/512} ≤ Y^{-1/2560}` for `P ≥ Y^{1/5}`. -/
theorem sec5_fejer : 2 * α < 1 / 100 ∧ (1 / 5 : ℚ) * (1 / 512) = 1 / 2560 := by
  norm_num [α]

/-- Lemma 4.2: the normalized boundary error `P³ H³ / R = P³ H² / Y` is `O(P⁻¹)`:
`3/5 + 2 · 16·10⁻⁶ - 1 < -1/5`.  Also `P² H³ = o(R)`. -/
theorem sec4_boundary :
    3 * (1 / 5 : ℚ) + 2 * (16 / 10 ^ 6) - 1 < -(1 / 5) ∧
      2 * (1 / 5 : ℚ) + 3 * (16 / 10 ^ 6) < 1 + 16 / 10 ^ 6 := by
  norm_num

/-! ## Sections 6 and 7 -/

/-- `σ = 0.000136`. -/
def σ : ℚ := 136 / 10 ^ 6

/-- `u = 0.00242`. -/
def u : ℚ := 242 / 10 ^ 5

/-- The final contradiction in Proposition 7.1: `66 σ = 0.008976 < 0.00968 = 4u`, i.e. the
collision exponent `64σ` beats the anticollision exponent `4u - 2σ`.  Also `4σ < 0.001`, so
`ρ = c₁ X^{-4σ}` is in the range of Lemma 6.4. -/
theorem sec7_contradiction :
    66 * σ = 8976 / 10 ^ 6 ∧ 4 * u = 968 / 10 ^ 5 ∧ 66 * σ < 4 * u ∧ 64 * σ < 4 * u - 2 * σ ∧
      4 * σ < 1 / 1000 := by
  norm_num [σ, u]

/-- Lemma 6.4: with `ρ ≥ X^{-0.001}` and `M ≥ X^{0.3}`, `ρ¹⁵ M ≥ X^{0.285}`; the label count
`ρ^{-3} · ρ^{-6} = ρ^{-9}` and Cauchy–Schwarz give `(ρ³ M)² / ρ^{-9} = ρ^{15} M²`.  The size
conditions `E = o(d⁷)` (`ρ^{-6}/N = o(ρ^{21})`) and `d³ M → ∞` hold. -/
theorem sec6_exponents :
    (3 / 10 : ℚ) - 15 * (1 / 1000) = 285 / 1000 ∧ (2 * 3 + 9 : ℚ) = 15 ∧
      (1 / 2 : ℚ) - 27 * (1 / 1000) > 0 ∧ (3 / 10 : ℚ) - 9 * (1 / 1000) > 0 := by
  norm_num

/-! ## Section 8 -/

/-- Base-`X` logarithms of `R` and `Z` in (8.1). -/
def b₀ : ℚ := 1 / 100
def zexp : ℚ := 162 / 10 ^ 5

/-- `‖F‖_{U²}⁴ ≤ X^{o(1)} R^{-1}` gives `‖F‖_{U²} ≤ X^{-0.0025} < X^{-0.00248}`, and
`0.00248 > u = 0.00242`, as Proposition 7.1 requires. -/
theorem sec8_U2 : b₀ / 4 = 25 / 10 ^ 4 ∧ (248 : ℚ) / 10 ^ 5 < b₀ / 4 ∧ u < 248 / 10 ^ 5 := by
  norm_num [b₀, u]

/-- The four terms in the proof of Proposition 8.4:
`X^{-σ}`, `X^{-σ/2} B⁴`, `Z^{3/2} X^{-0.00248} B⁶ = X^{-0.00005} B⁶`, `Z^{-1/96} B⁷`. -/
theorem sec8_terms :
    σ = 136 / 10 ^ 6 ∧ σ / 2 = 68 / 10 ^ 6 ∧ 3 / 2 * zexp - 248 / 10 ^ 5 = -(5 / 10 ^ 5) ∧
      zexp / 96 = 16875 / 10 ^ 9 := by
  norm_num [σ, zexp]

/-- The four savings for `B`: `0.000136/8`, `0.000068/4`, `0.00005/2`, `0.000016875`, each
strictly greater than `0.0000165`. -/
theorem sec8_savings :
    (136 / 10 ^ 6 : ℚ) / 8 = 17 / 10 ^ 6 ∧ (68 / 10 ^ 6 : ℚ) / 4 = 17 / 10 ^ 6 ∧
      (5 / 10 ^ 5 : ℚ) / 2 = 25 / 10 ^ 6 ∧
      (165 : ℚ) / 10 ^ 7 < 17 / 10 ^ 6 ∧ (165 : ℚ) / 10 ^ 7 < 25 / 10 ^ 6 ∧
      (165 : ℚ) / 10 ^ 7 < 16875 / 10 ^ 9 := by
  norm_num

/-- Range checks in Section 8: `2R⁵ < X`, `X^{0.3}/R ≥ T R²` (`T = R^{3/2}`),
`X^{-1} R^{16} (1 + T) ≪ X^{-1/2}` and `R^{-4} ≥ X^{-1}`. -/
theorem sec8_ranges :
    5 * b₀ < 1 ∧ 3 / 2 * b₀ + 2 * b₀ ≤ 3 / 10 - b₀ ∧ -1 + 16 * b₀ + 3 / 2 * b₀ < -(1 / 2) ∧
      4 * b₀ ≤ 1 := by
  norm_num [b₀]

/-- **The last step of Proposition 8.4.**  If `X ≥ 1`, `B ≥ 0`, `ε ≥ 0` and
`B⁸ ≤ X^ε (X^{-0.000136} + X^{-0.000068} B⁴ + X^{-0.00005} B⁶ + X^{-0.000016875} B⁷)`, then
`B ≤ 4 X^ε X^{-0.000016875}`.  (Here `X^ε` stands for the `X^{o(1)}` of the paper.) -/
theorem bootstrap {X B ε : ℝ} (hX : 1 ≤ X) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h : B ^ 8 ≤ X ^ ε * (X ^ (-(136 / 10 ^ 6 : ℝ)) + X ^ (-(68 / 10 ^ 6 : ℝ)) * B ^ 4 +
      X ^ (-(5 / 10 ^ 5 : ℝ)) * B ^ 6 + X ^ (-(16875 / 10 ^ 9 : ℝ)) * B ^ 7)) :
    B ≤ 4 * (X ^ ε * X ^ (-(16875 / 10 ^ 9 : ℝ))) := by
  have hX0 : 0 ≤ X := by linarith
  set w := X ^ (-(16875 / 10 ^ 9 : ℝ)) with hw
  set e := X ^ ε with he
  have hw0 : 0 ≤ w := Real.rpow_nonneg hX0 _
  have he1 : 1 ≤ e := Real.one_le_rpow hX hε
  -- each power of `X` is dominated by a power of `w`
  have hlow : ∀ c : ℝ, 16875 / 10 ^ 9 ≤ c → X ^ (-c) ≤ w := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have h1 : X ^ (-(136 / 10 ^ 6 : ℝ)) ≤ w ^ 8 := by
    have : X ^ (-(136 / 10 ^ 6 : ℝ)) = (X ^ (-(17 / 10 ^ 6 : ℝ))) ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast hX0]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) (hlow _ (by norm_num)) 8
  have h2 : X ^ (-(68 / 10 ^ 6 : ℝ)) ≤ w ^ 4 := by
    have : X ^ (-(68 / 10 ^ 6 : ℝ)) = (X ^ (-(17 / 10 ^ 6 : ℝ))) ^ (4 : ℕ) := by
      rw [← Real.rpow_mul_natCast hX0]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) (hlow _ (by norm_num)) 4
  have h3 : X ^ (-(5 / 10 ^ 5 : ℝ)) ≤ w ^ 2 := by
    have : X ^ (-(5 / 10 ^ 5 : ℝ)) = (X ^ (-(25 / 10 ^ 6 : ℝ))) ^ (2 : ℕ) := by
      rw [← Real.rpow_mul_natCast hX0]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) (hlow _ (by norm_num)) 2
  -- put `v = e w`; then `B⁸ ≤ v⁸ + v⁴ B⁴ + v² B⁶ + v B⁷`
  set v := e * w with hv
  have hv0 : 0 ≤ v := mul_nonneg (by linarith) hw0
  have hB4 : 0 ≤ B ^ 4 := by positivity
  have hB6 : 0 ≤ B ^ 6 := by positivity
  have hB7 : 0 ≤ B ^ 7 := by positivity
  have hmain : B ^ 8 ≤ v ^ 8 + v ^ 4 * B ^ 4 + v ^ 2 * B ^ 6 + v * B ^ 7 := by
    have he8 : e ≤ e ^ 8 := le_self_pow₀ he1 (by norm_num)
    have he4 : e ≤ e ^ 4 := le_self_pow₀ he1 (by norm_num)
    have he2 : e ≤ e ^ 2 := le_self_pow₀ he1 (by norm_num)
    have hw8 : 0 ≤ w ^ 8 := by positivity
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have hw2 : 0 ≤ w ^ 2 := by positivity
    calc B ^ 8 ≤ e * (w ^ 8 + w ^ 4 * B ^ 4 + w ^ 2 * B ^ 6 + w * B ^ 7) := by
          refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          gcongr
      _ = e * w ^ 8 + e * w ^ 4 * B ^ 4 + e * w ^ 2 * B ^ 6 + e * w * B ^ 7 := by ring
      _ ≤ e ^ 8 * w ^ 8 + e ^ 4 * w ^ 4 * B ^ 4 + e ^ 2 * w ^ 2 * B ^ 6 + e * w * B ^ 7 := by
          gcongr
      _ = v ^ 8 + v ^ 4 * B ^ 4 + v ^ 2 * B ^ 6 + v * B ^ 7 := by rw [hv]; ring
  by_contra hcon
  push Not at hcon
  -- `v < B/4` makes the right side smaller than `B⁸`
  have hvB : v < B / 4 := by linarith
  have hBpos : 0 < B := by linarith
  have k8 : v ^ 8 ≤ (B / 4) ^ 8 := pow_le_pow_left₀ hv0 hvB.le 8
  have k4 : v ^ 4 ≤ (B / 4) ^ 4 := pow_le_pow_left₀ hv0 hvB.le 4
  have k2 : v ^ 2 ≤ (B / 4) ^ 2 := pow_le_pow_left₀ hv0 hvB.le 2
  have : v ^ 8 + v ^ 4 * B ^ 4 + v ^ 2 * B ^ 6 + v * B ^ 7 <
      (B / 4) ^ 8 + (B / 4) ^ 4 * B ^ 4 + (B / 4) ^ 2 * B ^ 6 + (B / 4) * B ^ 7 := by
    have hB7' : 0 < B ^ 7 := by positivity
    have := mul_lt_mul_of_pos_right hvB hB7'
    gcongr
  have hB8 : (B / 4) ^ 8 + (B / 4) ^ 4 * B ^ 4 + (B / 4) ^ 2 * B ^ 6 + (B / 4) * B ^ 7 < B ^ 8 := by
    have : 0 < B ^ 8 := by positivity
    nlinarith
  linarith

/-- With the `o(1)` at most `3.75 · 10⁻⁷`, `bootstrap` gives exactly the bound
`‖F‖_{U³} ≤ 4 X^{-1.65·10⁻⁵}` of Proposition 8.4. -/
theorem bootstrap_prop84 {X B ε : ℝ} (hX : 1 ≤ X) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hε' : ε ≤ 375 / 10 ^ 9)
    (h : B ^ 8 ≤ X ^ ε * (X ^ (-(136 / 10 ^ 6 : ℝ)) + X ^ (-(68 / 10 ^ 6 : ℝ)) * B ^ 4 +
      X ^ (-(5 / 10 ^ 5 : ℝ)) * B ^ 6 + X ^ (-(16875 / 10 ^ 9 : ℝ)) * B ^ 7)) :
    B ≤ 4 * X ^ (-(165 / 10 ^ 7 : ℝ)) := by
  refine (bootstrap hX hB hε h).trans ?_
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_add hX0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    (by norm_num)

/-- Lemma 8.2: `min(1, z) ≤ z^{1/4}` for `z ≥ 0`, applied to `z = g^{1/2} d^{-1/24}`. -/
theorem min_le_rpow {z : ℝ} (hz : 0 ≤ z) : min 1 z ≤ z ^ (1 / 4 : ℝ) := by
  rcases le_total z 1 with h | h
  · rw [min_eq_right h]
    exact Real.self_le_rpow_of_le_one hz h (by norm_num)
  · rw [min_eq_left h]
    exact Real.one_le_rpow h (by norm_num)

/-- Lemma 8.1: `k = ⌊a/2⌋ ≥ a/3` for `a ≥ 2`. -/
theorem floor_half_ge_third (a : ℕ) (ha : 2 ≤ a) : a ≤ 3 * (a / 2) := by omega

/-! ## Section 9 -/

/-- The parameters (9.1) as base-`L` exponents: `c = 1.6 · 10⁻⁵`, `λ = c/32`,
`E = L^{1/24}`, `H = L^{0.09}`, `D_* = L^{0.36}`. -/
def c : ℚ := 16 / 10 ^ 6
def lam : ℚ := c / 32
def eE : ℚ := 1 / 24
def eH : ℚ := 9 / 100
def eD : ℚ := 36 / 100

theorem sec9_lambda : lam = 1 / 2000000 ∧ 16 * lam = 8 / 10 ^ 6 ∧ 64 * lam = 2 * c := by
  norm_num [lam, c]

/-- The power check: `E²/H = L^{-1/150}`, `E⁴H²/D_* = L^{-1/75}`, `E⁶ D_* H⁴ / L = L^{-0.03}`. -/
theorem sec9_power_check :
    2 * eE - eH = -(1 / 150) ∧ 4 * eE + 2 * eH - eD = -(1 / 75) ∧
      6 * eE + eD + 4 * eH - 1 = -(3 / 100) := by
  norm_num [eE, eH, eD]

/-- From the three ratios to the conclusion: `|V*|/V₀ ≪ L^{-0.015}` (half of `0.03`) is below
`L^{-1/75}`; then `|W|/(Y²L²S²) ≪ L^{-1/150}` and `S/Y² ≪ L^{-1/300}`, better than
`L^{-1/1000}`. -/
theorem sec9_conclusion :
    (3 / 100 : ℚ) / 2 > 1 / 75 ∧ (1 / 75 : ℚ) / 2 = 1 / 150 ∧ (1 / 150 : ℚ) / 2 = 1 / 300 ∧
      (1 / 300 : ℚ) > 1 / 1000 := by
  norm_num

/-- The number of triples `(d, π, π̃)` is at most `L²²`:
`1 + 2/24 + 2 (0.09 + 3 + 2(1 + 2/24) + 4(1 + 0.09 + 2/24)) = 1259/60 < 22`. -/
theorem sec9_triples :
    1 + 2 * eE + 2 * (eH + 3 + 2 * (1 + 2 * eE) + 4 * (1 + eH + 2 * eE)) = 1259 / 60 ∧
      (1259 / 60 : ℚ) < 22 := by
  norm_num [eE, eH]

/-- Common moduli: `|a g ℓ² d r r' p p'| = O(L^{7 + 0.09 + 6/24})`, and the product for the two
choices is at most `L¹⁶ = H₁`; coefficient heights `O(L · L² H E²)` are below `L⁴`. -/
theorem sec9_moduli :
    eH + 2 + (1 + 2 * eE) + 2 * (1 + 2 * eE) + 2 = 7 + 9 / 100 + 6 / 24 ∧
      2 * (7 + 9 / 100 + 6 / 24 : ℚ) < 16 ∧ 1 + 2 + eH + 2 * eE < 4 := by
  norm_num [eH, eE]

/-- Distinct directions: `Y^{2 - 2·10⁻⁵} L²² ≪ Y² L^{-1/2}` (as `22 λ < 2·10⁻⁵ - λ/2`), and
`L²² · L · M² (L^{-24} + L^{16+24-64}) ≪ Y² L^{-1/2}` using `M² ≤ Y² E²`. -/
theorem sec9_distinct :
    22 * lam < 2 / 10 ^ 5 - lam / 2 ∧ (16 + 24 - 64 : ℚ) = -24 ∧
      22 + 1 + 2 * eE - 24 < -(1 / 2) := by
  norm_num [lam, c, eE]

/-- The counts `D_* H T / S` and `H²/(S T)` tend to infinity: `0.36 + 0.09 - 1/24 > 0` and
`2 · 0.09 - 2/24 > 0`. -/
theorem sec9_counts : eD + eH - eE > 0 ∧ 2 * eH - 2 * eE > 0 := by
  norm_num [eD, eH, eE]

/-- **The ratio inequalities of Section 9.**  For `1 ≤ S ≤ E`, `0 < T ≤ E` and
`U₀ = max(1, S/T)`:
`(T/S)² U₀² ≤ E²`, `T² U₀ ≤ E²`, `T⁴ U₀³ / S² ≤ E⁴`, `(T/S)⁴ U₀⁴ ≤ E⁴`, `T⁶ U₀⁵ / S⁴ ≤ E⁶`. -/
theorem ratio_bounds {S T E : ℝ} (hS : 1 ≤ S) (hSE : S ≤ E) (hT : 0 < T) (hTE : T ≤ E) :
    (T / S) ^ 2 * (max 1 (S / T)) ^ 2 ≤ E ^ 2 ∧ T ^ 2 * max 1 (S / T) ≤ E ^ 2 ∧
      T ^ 4 * (max 1 (S / T)) ^ 3 / S ^ 2 ≤ E ^ 4 ∧
      (T / S) ^ 4 * (max 1 (S / T)) ^ 4 ≤ E ^ 4 ∧
      T ^ 6 * (max 1 (S / T)) ^ 5 / S ^ 4 ≤ E ^ 6 := by
  have hS0 : 0 < S := by linarith
  have hE1 : 1 ≤ E := hS.trans hSE
  have hE0 : 0 < E := by linarith
  have hTS : T * S ≤ E ^ 2 := by nlinarith
  have hTS4 : T * S ≤ E ^ 4 := hTS.trans (pow_le_pow_right₀ hE1 (by norm_num))
  have hTS6 : T * S ≤ E ^ 6 := hTS.trans (pow_le_pow_right₀ hE1 (by norm_num))
  rcases le_total 1 (S / T) with h | h
  · -- `U₀ = S/T`
    rw [max_eq_right h]
    have e1 : (T / S) ^ 2 * (S / T) ^ 2 = 1 := by field_simp
    have e2 : T ^ 2 * (S / T) = T * S := by field_simp
    have e3 : T ^ 4 * (S / T) ^ 3 / S ^ 2 = T * S := by field_simp
    have e4 : (T / S) ^ 4 * (S / T) ^ 4 = 1 := by field_simp
    have e5 : T ^ 6 * (S / T) ^ 5 / S ^ 4 = T * S := by field_simp
    rw [e1, e2, e3, e4, e5]
    exact ⟨one_le_pow₀ hE1, hTS, hTS4, one_le_pow₀ hE1, hTS6⟩
  · -- `U₀ = 1`
    rw [max_eq_left h]
    have hTS' : T / S ≤ E := (div_le_self hT.le hS).trans hTE
    have hTS0 : 0 ≤ T / S := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using pow_le_pow_left₀ hTS0 hTS' 2
    · simpa using pow_le_pow_left₀ hT.le hTE 2
    · rw [one_pow, mul_one, div_le_iff₀ (by positivity)]
      calc T ^ 4 ≤ E ^ 4 := pow_le_pow_left₀ hT.le hTE 4
        _ ≤ E ^ 4 * S ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS)
    · simpa using pow_le_pow_left₀ hTS0 hTS' 4
    · rw [one_pow, mul_one, div_le_iff₀ (by positivity)]
      calc T ^ 6 ≤ E ^ 6 := pow_le_pow_left₀ hT.le hTE 6
        _ ≤ E ^ 6 * S ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS)

/-! ## Section 10 -/

/-- Base-`Y` exponents in Section 10, with `M ≤ Y^{1 + λ/24}`, `R = M^{0.01}`:
`R² T₀ = M^{0.035} ≤ Y^{0.0351}`, `k ≤ R ≤ Y^{0.01001}`,
`max(z k N, Q/z) ≤ Y^{1.0202}`, `k N Q ≤ Y^{2.0101}`, `N R³ ≤ Y^{1.04}`. -/
theorem sec10_ranges :
    (35 / 1000 : ℚ) * (1 + lam / 24) ≤ 351 / 10000 ∧ (1 / 100 : ℚ) * (1 + lam / 24) ≤ 1001 / 100000 ∧
      2 * (1001 / 100000 : ℚ) + 1 / 10000 + 1 ≤ 10202 / 10000 ∧ 1 + lam / 24 ≤ 10202 / 10000 ∧
      1001 / 100000 + 1 + (1 + lam / 24) ≤ 20101 / 10000 ∧ 1 + 3 * (1001 / 100000 : ℚ) < 104 / 100 := by
  norm_num [lam, c]

/-- The Bettin–Chandee bound in Section 10:
`1 + λ/24 + max(2.0101 · 7/20 + 1.0202/4, 2.0101 · 3/8 + 1.0202/8) < 1.9587`,
then `1.9587 + 0.01001/2 < 1.964` and `1.964 + 0.0351 = 1.9991 < 2`. -/
theorem sec10_BC :
    1 + lam / 24 + (20101 / 10000 * (7 / 20) + 10202 / 10000 / 4) < 19587 / 10000 ∧
      1 + lam / 24 + (20101 / 10000 * (3 / 8) + 10202 / 10000 / 8) < 19587 / 10000 ∧
      (19587 / 10000 : ℚ) + 1001 / 100000 / 2 < 1964 / 1000 ∧
      (1964 / 1000 : ℚ) + 351 / 10000 = 19991 / 10000 ∧ (19991 / 10000 : ℚ) < 2 := by
  norm_num [lam, c]

/-- Powerful moduli in Section 10 cost `Y^{2 - 0.00005}`; the conductor cut `F P_W` saves
`R^{0.2 - 0.5}`. -/
theorem sec10_misc : (-(5 : ℚ) / 10 ^ 5) < 0 ∧ 2 * (1 / 10 : ℚ) - 1 / 2 < 0 := by norm_num

/-! ## Section 11 -/

def η : ℚ := 1 / 10 ^ 8
def θ : ℚ := 101 / 10 ^ 10
def δ : ℚ := 102 / 10 ^ 10

/-- `η < θ < δ < λ/48 = 1/96 000 000`. -/
theorem sec11_chain : η < θ ∧ θ < δ ∧ δ < lam / 48 ∧ lam / 48 = 1 / 96000000 := by
  norm_num [η, θ, δ, lam, c]

/-- For every `0 < η < 1/96 000 000` there are `θ, δ` strictly between `η` and `λ/48` in the
indicated order. -/
theorem sec11_choice {η : ℝ} (hη : η < 1 / 96000000) :
    ∃ θ δ : ℝ, η < θ ∧ θ < δ ∧ δ < 1 / 96000000 :=
  ⟨η + (1 / 96000000 - η) / 3, η + 2 * (1 / 96000000 - η) / 3, by linarith, by linarith,
    by linarith⟩

/-- `z⁷ > 2x` for `z = x^{0.16}`; the decomposition stops at `j = 6`. -/
theorem sec11_seven : 7 * (16 / 100 : ℚ) > 1 := by norm_num

/-- Three intervals (Section 11.2): `f² g ≤ x^{0.012}`, `m ≥ x^{0.488}` and
`0.012 + max((0.41 - 0.5)/2, 1/3 - 3/8, -0.488/4) < -0.028`; the range `D > x^{0.01}` gives
`x^{0.001 - 0.01} ≤ x^{-0.008}`; the total `Q² x^{3·10⁻⁶ - 0.008}` is negligible. -/
theorem sec11_three_intervals :
    2 * (1 / 1000 : ℚ) + 1 / 100 = 12 / 1000 ∧ (1 / 2 : ℚ) - 1 / 1000 - 1 / 100 > 488 / 1000 ∧
      12 / 1000 + (41 / 100 - 1 / 2) / 2 < -(28 / 1000 : ℚ) ∧
      12 / 1000 + (1 / 3 - 3 / 8) < -(28 / 1000 : ℚ) ∧
      12 / 1000 - 488 / 1000 / 4 < -(28 / 1000 : ℚ) ∧
      (1 / 1000 : ℚ) - 1 / 100 < -(8 / 1000) ∧
      1 + 2 * δ + 3 / 10 ^ 6 - 8 / 1000 < 1 := by
  norm_num [δ]

/-! ## Appendix A -/

/-- `c₂ = 2 · 10⁻⁸ > 2^{-26}`. -/
theorem appA_c2 : (1 : ℚ) / 2 ^ 26 < 2 / 10 ^ 8 := by norm_num

/-- If `A₁ < 2^n` then `η = 2^{-56} c₃ = 2^{-56} c₂ / (2^{11} A₁) > 2^{-(56+26+11+n)}`.
With `n = 4890` (the bit length computed in `AppendixA`) this is `2^{-4983}`. -/
theorem appA_eta {A₁ : ℝ} {n : ℕ} (hA0 : 0 < A₁) (hA : A₁ < 2 ^ n) :
    (1 : ℝ) / (2 ^ 56 * 2 ^ 11 * (2 ^ 26 * 2 ^ n)) < (1 / 2 ^ 56) * ((2 / 10 ^ 8) / (2 ^ 11 * A₁)) := by
  have h26 : (1 : ℝ) < 2 / 10 ^ 8 * 2 ^ 26 := by norm_num
  have hT0 : (0 : ℝ) < 2 ^ n := by positivity
  have eq : (1 / 2 ^ 56 : ℝ) * ((2 / 10 ^ 8) / (2 ^ 11 * A₁)) =
      (2 / 10 ^ 8) / (2 ^ 56 * 2 ^ 11 * A₁) := by
    field_simp
  rw [eq, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : 2 ^ 56 * 2 ^ 11 * A₁ < 2 ^ 56 * 2 ^ 11 * (2 : ℝ) ^ n := by gcongr
  have h2 : 2 ^ 56 * 2 ^ 11 * (2 : ℝ) ^ n < 2 ^ 56 * 2 ^ 11 * 2 ^ n * (2 / 10 ^ 8 * 2 ^ 26) :=
    lt_mul_of_one_lt_right (by positivity) h26
  calc (2 : ℝ) ^ 56 * 2 ^ 11 * A₁ < 2 ^ 56 * 2 ^ 11 * 2 ^ n * (2 / 10 ^ 8 * 2 ^ 26) := h1.trans h2
    _ = 2 / 10 ^ 8 * (2 ^ 56 * 2 ^ 11 * (2 ^ 26 * 2 ^ n)) := by ring

/-- The exponent bookkeeping: `56 + 11 + 26 + 4890 = 4983 < 5000`. -/
theorem appA_exponent : 56 + 11 + 26 + 4890 = 4983 ∧ 4983 < 5000 := by norm_num

/-- Parameter ranges in Appendix A (with `λ = 2^{-27} c`): `400 λ < c/2`. -/
theorem appA_lambda {c : ℝ} (hc : 0 < c) : 400 * (c / 2 ^ 27) < c / 2 := by
  have : (400 : ℝ) / 2 ^ 27 < 1 / 2 := by norm_num
  nlinarith

/-! ## Appendix B -/

/-- `2 + l/(l-k+1) ≤ 3l/(l-k+1)` for `1 ≤ k ≤ l`, which gives the growth exponent
`3^{n_k - k} binom(n_k - 1, k - 1)`. -/
theorem appB_exponent {k l : ℝ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    2 + l / (l - k + 1) ≤ 3 * l / (l - k + 1) := by
  have hpos : 0 < l - k + 1 := by linarith
  have e : 3 * l / (l - k + 1) = 2 + l / (l - k + 1) + 2 * (k - 1) / (l - k + 1) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ 2 * (k - 1) / (l - k + 1) := div_nonneg (by linarith) hpos.le
  linarith

end FixedClass.Params
