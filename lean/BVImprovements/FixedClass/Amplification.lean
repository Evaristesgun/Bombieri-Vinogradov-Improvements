import Mathlib

/-!
# The algebra of the amplification (Section 9)

W. Zhou, Hexagon 2612.09480v1, Section 9 (proof of Proposition 9.1).  This file verifies every
exact identity and every divisibility equivalence used in the three squares of the
amplification:

* the recovery formulas (9.2) and their derivation from the congruences;
* the lifting identities behind (9.3) and the equivalences they give;
* the two expressions for the minor `d` in (9.4), `det(X₀, B) = a d` and `s b = t ℓ m + a r`;
* the recovery formulas (9.6) for `s, v, t, u`;
* the two linear forms `L_{π,1}, L_{π,2}`, their numerator rows and the determinant
  `ℓ d (k r' - k' r)`;
* the facts used in the count of repeated directions: `p ℓ d m₂ = h₀ (A b + C b')`,
  `s (p m - b) = r (m n - a)`, `k (C r' + A r) = r (A j + C j')` and `C r' + A r ≠ 0`.

The variable names follow the paper.  Primed variables of the paper are written with a
trailing `'` where Lean allows it, otherwise with suffix `₂` (for `m₂`) and `'` (for the copy).
All statements are proved; they are exact identities over `ℤ` (most hold in any commutative
ring).
-/

namespace FixedClass.Amplification

section FirstSquare

variable {g s t p ℓ r n : ℤ}

/-- `q₁ p - q₂ ℓ = g (s p - t ℓ)` for `q₁ = g s`, `q₂ = g t`. -/
theorem first_square (g s t p ℓ : ℤ) : (g * s) * p - (g * t) * ℓ = g * (s * p - t * ℓ) := by
  ring

end FirstSquare

section Recovery

/-! ## (9.2): `ℓ m = j s + r v` and `p m₂ = k t + r u` -/

variable (s t p ℓ r n u v a m m₂ : ℤ)

/-- The identity behind the first recovery: reduce `r n = s p - t ℓ` modulo `s`. -/
theorem recover1_identity (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a) :
    t * (ℓ * m - r * v) = s * (p * m - r * u) - r * (m * n - a) := by
  linear_combination (-m) * hrn + r * ha

/-- The identity behind the second recovery: reduce `r n = s p - t ℓ` modulo `t`. -/
theorem recover1_identity₂ (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a) :
    s * (p * m₂ - r * u) = r * (m₂ * n - a) + t * (ℓ * m₂ - r * v) := by
  linear_combination m₂ * hrn - r * ha

/-- **(9.2), first formula.**  If `s ∣ m n - a` and `(s, t) = 1`, then `s ∣ ℓ m - r v`,
i.e. `ℓ m = j s + r v` for an integer `j`. -/
theorem recover1 (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a) (hst : IsCoprime s t)
    (hcong : s ∣ m * n - a) : ∃ j, ℓ * m = j * s + r * v := by
  have h : s ∣ t * (ℓ * m - r * v) := by
    rw [recover1_identity s t p ℓ r n u v a m hrn ha]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hcong _)
  obtain ⟨j, hj⟩ := hst.dvd_of_dvd_mul_left h
  exact ⟨j, by linear_combination hj⟩

/-- **(9.2), second formula.**  If `t ∣ m₂ n - a` and `(s, t) = 1`, then `t ∣ p m₂ - r u`,
i.e. `p m₂ = k t + r u` for an integer `k`. -/
theorem recover1₂ (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a) (hst : IsCoprime s t)
    (hcong : t ∣ m₂ * n - a) : ∃ k, p * m₂ = k * t + r * u := by
  have h : t ∣ s * (p * m₂ - r * u) := by
    rw [recover1_identity₂ s t p ℓ r n u v a m₂ hrn ha]
    exact dvd_add (dvd_mul_of_dvd_right hcong _) (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := hst.symm.dvd_of_dvd_mul_left h
  exact ⟨k, by linear_combination hk⟩

end Recovery

section Lift

/-! ## (9.3): the lift back to the original moduli -/

variable {s t p ℓ r n u v a m m₂ j k g : ℤ}

/-- `s (v p - u ℓ + j n) = ℓ (m n - a)`. -/
theorem lift_identity (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a)
    (hj : ℓ * m = j * s + r * v) : s * (v * p - u * ℓ + j * n) = ℓ * (m * n - a) := by
  linear_combination (-n) * hj + v * hrn - ℓ * ha

/-- `t (v p - u ℓ + k n) = p (m₂ n - a)`. -/
theorem lift_identity₂ (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a)
    (hk : p * m₂ = k * t + r * u) : t * (v * p - u * ℓ + k * n) = p * (m₂ * n - a) := by
  linear_combination (-n) * hk + u * hrn - p * ha

/-- **(9.3), first condition.**  For `s, ℓ ≠ 0`: `g ℓ ∣ v p - u ℓ + j n ↔ g s ∣ m n - a`.
No coprimality of `g` with `s t` is needed, as the paper remarks. -/
theorem lift_iff (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a)
    (hj : ℓ * m = j * s + r * v) (hs : s ≠ 0) (hℓ : ℓ ≠ 0) :
    g * ℓ ∣ v * p - u * ℓ + j * n ↔ g * s ∣ m * n - a := by
  have key := lift_identity hrn ha hj
  constructor
  · intro h
    have h1 : g * ℓ * s ∣ s * (v * p - u * ℓ + j * n) := by
      rw [mul_comm s]; exact mul_dvd_mul_right h s
    rw [key] at h1
    have h2 : ℓ * (g * s) ∣ ℓ * (m * n - a) := by
      have : g * ℓ * s = ℓ * (g * s) := by ring
      rwa [this] at h1
    exact (mul_dvd_mul_iff_left hℓ).mp h2
  · intro h
    have h1 : s * (g * ℓ) ∣ s * (v * p - u * ℓ + j * n) := by
      rw [key]
      have : s * (g * ℓ) = ℓ * (g * s) := by ring
      rw [this]
      exact mul_dvd_mul_left ℓ h
    exact (mul_dvd_mul_iff_left hs).mp h1

/-- **(9.3), second condition.**  For `t, p ≠ 0`: `g p ∣ v p - u ℓ + k n ↔ g t ∣ m₂ n - a`. -/
theorem lift_iff₂ (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a)
    (hk : p * m₂ = k * t + r * u) (ht : t ≠ 0) (hp : p ≠ 0) :
    g * p ∣ v * p - u * ℓ + k * n ↔ g * t ∣ m₂ * n - a := by
  have key := lift_identity₂ hrn ha hk
  constructor
  · intro h
    have h1 : g * p * t ∣ t * (v * p - u * ℓ + k * n) := by
      rw [mul_comm t]; exact mul_dvd_mul_right h t
    rw [key] at h1
    have h2 : p * (g * t) ∣ p * (m₂ * n - a) := by
      have : g * p * t = p * (g * t) := by ring
      rwa [this] at h1
    exact (mul_dvd_mul_iff_left hp).mp h2
  · intro h
    have h1 : t * (g * p) ∣ t * (v * p - u * ℓ + k * n) := by
      rw [key]
      have : t * (g * p) = p * (g * t) := by ring
      rw [this]
      exact mul_dvd_mul_left p h
    exact (mul_dvd_mul_iff_left ht).mp h1

end Lift

section Minor

/-! ## (9.4)–(9.6): the minor and the recoveries

Two copies share the outer variables `g, s, t, ℓ` and hence `u, v`.  The second copy has
`m', r', j', k', p', m₂'`. -/

variable {s t ℓ u v a m m' r r' j j' d : ℤ}

/-- The two expressions for the minor agree: `ℓ (r' m - r m') = s (j r' - j' r)`. -/
theorem minor_identity (hj : ℓ * m = j * s + r * v) (hj' : ℓ * m' = j' * s + r' * v) :
    ℓ * (r' * m - r * m') = s * (j * r' - j' * r) := by
  linear_combination r' * hj - r * hj'

/-- **(9.4)**: since `(ℓ, s) = 1` the minor is integral: there is `d` with
`ℓ d = j r' - j' r` and `s d = r' m - r m'`. -/
theorem minor_integral (hj : ℓ * m = j * s + r * v) (hj' : ℓ * m' = j' * s + r' * v)
    (hℓs : IsCoprime ℓ s) (hs : s ≠ 0) :
    ∃ d, ℓ * d = j * r' - j' * r ∧ s * d = r' * m - r * m' := by
  have key := minor_identity hj hj'
  have hdvd : s ∣ ℓ * (r' * m - r * m') := ⟨_, key⟩
  obtain ⟨d, hd⟩ := hℓs.symm.dvd_of_dvd_mul_left hdvd
  refine ⟨d, ?_, by linear_combination -hd⟩
  have : s * (ℓ * d) = s * (j * r' - j' * r) := by
    rw [← key, hd]; ring
  exact mul_left_cancel₀ hs this

variable (b b' : ℤ)

/-- `s b = t ℓ m + a r` for `b = j t + r u`. -/
theorem s_mul_b (ha : s * u - t * v = a) (hj : ℓ * m = j * s + r * v) (hb : b = j * t + r * u) :
    s * b = t * ℓ * m + a * r := by
  rw [hb]; linear_combination (-t) * hj + r * ha

/-- `m j' - m' j = -v d` (for `ℓ ≠ 0`). -/
theorem v_recovery (hj : ℓ * m = j * s + r * v) (hj' : ℓ * m' = j' * s + r' * v)
    (hdℓ : ℓ * d = j * r' - j' * r) (hℓ : ℓ ≠ 0) : m * j' - m' * j = -(v * d) := by
  apply mul_left_cancel₀ hℓ
  linear_combination j' * hj - j * hj' + v * hdℓ

/-- **`det(X₀, B) = a d`** for `X₀ = (m, m')`, `B = (b, b')`. -/
theorem det_X0_B (ha : s * u - t * v = a) (hj : ℓ * m = j * s + r * v)
    (hj' : ℓ * m' = j' * s + r' * v) (hdℓ : ℓ * d = j * r' - j' * r)
    (hds : s * d = r' * m - r * m') (hℓ : ℓ ≠ 0)
    (hb : b = j * t + r * u) (hb' : b' = j' * t + r' * u) :
    m * b' - m' * b = a * d := by
  have hv := v_recovery hj hj' hdℓ hℓ
  rw [hb, hb']
  linear_combination t * hv - u * hds + d * ha

/-- **(9.6)**: `s d = r' m - r m'`, `v d = j m' - j' m`, `ℓ d t = r' b - r b'`,
`ℓ d u = j b' - j' b`. -/
theorem recover3 (hj : ℓ * m = j * s + r * v) (hj' : ℓ * m' = j' * s + r' * v)
    (hdℓ : ℓ * d = j * r' - j' * r) (hds : s * d = r' * m - r * m') (hℓ : ℓ ≠ 0)
    (hb : b = j * t + r * u) (hb' : b' = j' * t + r' * u) :
    s * d = r' * m - r * m' ∧ v * d = j * m' - j' * m ∧
      ℓ * d * t = r' * b - r * b' ∧ ℓ * d * u = j * b' - j' * b := by
  have hv := v_recovery hj hj' hdℓ hℓ
  refine ⟨hds, by linear_combination hv, ?_, ?_⟩
  · rw [hb, hb']; linear_combination t * hdℓ
  · rw [hb, hb']; linear_combination u * hdℓ

end Minor

section Forms

/-! ## The two linear forms after the third square -/

variable {t ℓ u p p' r r' j j' k k' d m₂ m₂' b b' : ℤ}

/-- `L_{π,1}(B) = (b + (k - j) t) / p = m₂`. -/
theorem L1_eq (hk : p * m₂ = k * t + r * u) (hb : b = j * t + r * u) :
    b + (k - j) * t = p * m₂ := by
  rw [hb]; linear_combination -hk

/-- `L_{π,2}(B) = (b' + (k' - j') t) / p' = m₂'`. -/
theorem L2_eq (hk' : p' * m₂' = k' * t + r' * u) (hb' : b' = j' * t + r' * u) :
    b' + (k' - j') * t = p' * m₂' := by
  rw [hb']; linear_combination -hk'

/-- Numerator row of `L_{π,1}` at common denominator `p ℓ d`:
`ℓ d (b + (k - j) t) = (k r' - r j') b + r (j - k) b'`. -/
theorem row1 (hdℓ : ℓ * d = j * r' - j' * r) (htd : ℓ * d * t = r' * b - r * b') :
    ℓ * d * (b + (k - j) * t) = (k * r' - r * j') * b + r * (j - k) * b' := by
  linear_combination b * hdℓ + (k - j) * htd

/-- Numerator row of `L_{π,2}` at common denominator `p' ℓ d`:
`ℓ d (b' + (k' - j') t) = (k' - j') r' b + (j r' - k' r) b'`. -/
theorem row2 (hdℓ : ℓ * d = j * r' - j' * r) (htd : ℓ * d * t = r' * b - r * b') :
    ℓ * d * (b' + (k' - j') * t) = (k' - j') * r' * b + (j * r' - k' * r) * b' := by
  linear_combination b' * hdℓ + (k' - j') * htd

/-- **The determinant of the two numerator rows is `ℓ d (k r' - k' r)`.** -/
theorem rows_det (hdℓ : ℓ * d = j * r' - j' * r) :
    (k * r' - r * j') * (j * r' - k' * r) - r * (j - k) * ((k' - j') * r') =
      ℓ * d * (k * r' - k' * r) := by
  rw [hdℓ]; ring

end Forms

section Repeated

/-! ## Repeated directions -/

variable {s t ℓ u v p r r' j j' k d m n m₂ a b b' h₀ A C : ℤ}

/-- If the first row is `h₀ (A, C)` then `p ℓ d m₂ = h₀ (A b + C b')`. -/
theorem repeated_p (hk : p * m₂ = k * t + r * u) (hb : b = j * t + r * u)
    (hdℓ : ℓ * d = j * r' - j' * r) (htd : ℓ * d * t = r' * b - r * b')
    (hA : k * r' - r * j' = h₀ * A) (hC : r * (j - k) = h₀ * C) :
    p * ℓ * d * m₂ = h₀ * (A * b + C * b') := by
  have h1 := row1 (k := k) hdℓ htd
  have h2 := L1_eq hk hb
  linear_combination -ℓ * d * h2 + h1 + b * hA + b' * hC

/-- `s (p m - b) = r (m n - a)`, so `r ∣ p m - b`. -/
theorem repeated_r (hrn : s * p - t * ℓ = r * n) (ha : s * u - t * v = a)
    (hj : ℓ * m = j * s + r * v) (hb : b = j * t + r * u) :
    s * (p * m - b) = r * (m * n - a) := by
  rw [hb]; linear_combination m * hrn + t * hj - r * ha

/-- The direction fixes `k`: `k (C r' + A r) = r (A j + C j')`. -/
theorem repeated_k (hA : k * r' - r * j' = h₀ * A) (hC : r * (j - k) = h₀ * C) (hh : h₀ ≠ 0) :
    k * (C * r' + A * r) = r * (A * j + C * j') := by
  apply mul_left_cancel₀ hh
  linear_combination (-(r * (k - j))) * hA + (-(k * r' - r * j')) * hC

/-- The coefficient `C r' + A r` cannot vanish: otherwise `(A, C)` would be orthogonal to
both rows `(r, r')` and `(j, j')`, which are independent because `ℓ d ≠ 0`. -/
theorem repeated_coeff_ne_zero (hA : k * r' - r * j' = h₀ * A) (hC : r * (j - k) = h₀ * C)
    (hh : h₀ ≠ 0) (hr : r ≠ 0) (hAC : (A, C) ≠ (0, 0)) (hd : j * r' - j' * r ≠ 0) :
    C * r' + A * r ≠ 0 := by
  intro h0
  have hk := repeated_k hA hC hh
  rw [h0, mul_zero] at hk
  have h1 : A * j + C * j' = 0 := by
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact absurd h hr
    · exact h
  have hAd : A * (j * r' - j' * r) = 0 := by linear_combination r' * h1 - j' * h0
  have hCd : C * (j * r' - j' * r) = 0 := by linear_combination (-r) * h1 + j * h0
  have hA0 : A = 0 := (mul_eq_zero.mp hAd).resolve_right hd
  have hC0 : C = 0 := (mul_eq_zero.mp hCd).resolve_right hd
  exact hAC (by rw [hA0, hC0])

end Repeated

end FixedClass.Amplification
