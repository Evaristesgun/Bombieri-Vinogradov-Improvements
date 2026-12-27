import Mathlib

/-!
# Lemma 4.1 (local calculation)

W. Zhou, *Third-order uniformity and primes in a fixed residue class*, Hexagon 2612.09480v1,
Section 4, Lemma 4.1.

For a prime `P`, `C ∈ 𝔽_P^×` and a nontrivial additive character `ψ` of `𝔽_P` put
`K_C(x, y) = ψ(C / (x y))` for `x y ≠ 0` and `K_C(x, y) = 0` otherwise.  Then
```
| 𝔼_{x, y ∈ 𝔽_P, u, v ∈ 𝔽_P^4}  ∏_{I, J ⊆ {1,2,3,4}} 𝒞^{|I|+|J|} K_C(x + ∑_{i∈I} u_i, y + ∑_{j∈J} v_j) | ≪ P⁻¹,
```
where `𝒞` is complex conjugation.  We prove this with the explicit constant `31` for every
prime `P > 3` (`localCalculation`).  The paper takes `ψ = e_P`; any nontrivial additive
character works.

The proof follows the paper:

* terms with `x y = 0` vanish;
* substituting `u = x a`, `v = y b`, the product equals `ψ(C B(a) B(b) / (x y))`, where
  `B(a) = ∑_{S ⊆ [4]} (-1)^{|S|} / (1 + ∑_{i∈S} a_i)`, unless a denominator vanishes,
  in which case it is `0` (`cubeTerm_smul`);
* for fixed `a, b` the mean over `x, y ≠ 0` is `-1/(P-1)` unless `B(a) B(b) = 0`
  (`sum_units_units`);
* after clearing denominators `B` becomes a polynomial `N` of total degree at most `15`
  which is nonzero because `N(1,1,1,1) = 2¹² 3⁶` (the paper evaluates `B(1,1,1,1) = 1/5`),
  so by the Schwartz–Zippel lemma `B(a) = 0` for at most `15 P³` values of `a`.

Everything in this file is proved; there is no `sorry` and no axiom beyond Lean's standard ones.
-/

open Finset

namespace FixedClass.LocalPhase

variable {P : ℕ} [hP : Fact P.Prime]

/-! ## Definitions -/

/-- `1 + ∑_{i ∈ I} a_i`. -/
def alpha (a : Fin 4 → ZMod P) (I : Finset (Fin 4)) : ZMod P := 1 + ∑ i ∈ I, a i

/-- `B(a) = ∑_{S ⊆ [4]} (-1)^{|S|} / (1 + ∑_{i∈S} a_i)`. -/
def Bsum (a : Fin 4 → ZMod P) : ZMod P := ∑ I : Finset (Fin 4), (-1) ^ I.card / alpha a I

/-- No denominator of `B(a)` vanishes. -/
def Good (a : Fin 4 → ZMod P) : Prop := ∀ I : Finset (Fin 4), alpha a I ≠ 0

instance (a : Fin 4 → ZMod P) : Decidable (Good a) := by unfold Good; infer_instance

/-- The kernel `K_C(x, y)`. -/
noncomputable def K (ψ : AddChar (ZMod P) ℂ) (C x y : ZMod P) : ℂ :=
  if x * y = 0 then 0 else ψ (C / (x * y))

/-- `𝒞^n z`: complex conjugation applied `n` times. -/
noncomputable def conjPow (n : ℕ) (z : ℂ) : ℂ := (starRingEnd ℂ)^[n] z

/-- The product over the `2⁴ × 2⁴` vertices of the cube. -/
noncomputable def cubeTerm (ψ : AddChar (ZMod P) ℂ) (C x y : ZMod P) (u v : Fin 4 → ZMod P) :
    ℂ :=
  ∏ I : Finset (Fin 4), ∏ J : Finset (Fin 4),
    conjPow (I.card + J.card) (K ψ C (x + ∑ i ∈ I, u i) (y + ∑ j ∈ J, v j))

/-- The unnormalized cube sum over `x, y ∈ 𝔽_P` and `u, v ∈ 𝔽_P⁴`. -/
noncomputable def cubeSum (ψ : AddChar (ZMod P) ℂ) (C : ZMod P) : ℂ :=
  ∑ x : ZMod P, ∑ y : ZMod P, ∑ u : Fin 4 → ZMod P, ∑ v : Fin 4 → ZMod P, cubeTerm ψ C x y u v

/-! ## Elementary facts -/

lemma addChar_sum {ι : Type*} (ψ : AddChar (ZMod P) ℂ) (s : Finset ι) (f : ι → ZMod P) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma conjPow_zero (n : ℕ) : conjPow n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [conjPow, Function.iterate_succ_apply', ← conjPow, ih, map_zero]

lemma conjPow_addChar (ψ : AddChar (ZMod P) ℂ) (n : ℕ) (t : ZMod P) :
    conjPow n (ψ t) = ψ ((-1) ^ n * t) := by
  induction n with
  | zero => simp [conjPow]
  | succ n ih =>
    rw [conjPow, Function.iterate_succ_apply', ← conjPow, ih, ← AddChar.map_neg_eq_conj]
    congr 1
    ring

lemma alpha_empty (a : Fin 4 → ZMod P) : alpha a ∅ = 1 := by simp [alpha]

lemma K_zero_left (ψ : AddChar (ZMod P) ℂ) (C y : ZMod P) : K ψ C 0 y = 0 := by simp [K]

lemma K_zero_right (ψ : AddChar (ZMod P) ℂ) (C x : ZMod P) : K ψ C x 0 = 0 := by simp [K]

/-- If one vertex factor vanishes, so does the cube product. -/
lemma cubeTerm_eq_zero_of {ψ : AddChar (ZMod P) ℂ} {C x y : ZMod P} {u v : Fin 4 → ZMod P}
    (I J : Finset (Fin 4)) (h : K ψ C (x + ∑ i ∈ I, u i) (y + ∑ j ∈ J, v j) = 0) :
    cubeTerm ψ C x y u v = 0 := by
  unfold cubeTerm
  refine prod_eq_zero (mem_univ I) (prod_eq_zero (mem_univ J) ?_)
  rw [h, conjPow_zero]

lemma cubeTerm_x_zero (ψ : AddChar (ZMod P) ℂ) (C y : ZMod P) (u v : Fin 4 → ZMod P) :
    cubeTerm ψ C 0 y u v = 0 :=
  cubeTerm_eq_zero_of ∅ ∅ (by simp [K])

lemma cubeTerm_y_zero (ψ : AddChar (ZMod P) ℂ) (C x : ZMod P) (u v : Fin 4 → ZMod P) :
    cubeTerm ψ C x 0 u v = 0 :=
  cubeTerm_eq_zero_of ∅ ∅ (by simp [K])

/-! ## The substitution `u = x a`, `v = y b` -/

lemma vertex_smul (x : ZMod P) (a : Fin 4 → ZMod P) (I : Finset (Fin 4)) :
    x + ∑ i ∈ I, (x • a) i = x * alpha a I := by
  simp [alpha, mul_add, mul_sum]

/-- The alternating sum over the cube of `C / (x α_I y β_J)` is `C B(a) B(b) / (x y)`. -/
lemma alternating_sum (C x y : ZMod P) (a b : Fin 4 → ZMod P) :
    ∑ I : Finset (Fin 4), ∑ J : Finset (Fin 4),
        (-1) ^ (I.card + J.card) * (C / (x * alpha a I * (y * alpha b J))) =
      C * Bsum a * Bsum b / (x * y) := by
  simp only [Bsum, mul_sum, sum_mul, sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  rw [pow_add]
  ring

/-- **The cube product after substitution.**  For `x, y ≠ 0` the product at
`(x, y, x a, y b)` is `ψ(C B(a) B(b) / (x y))` if no denominator vanishes and `0` otherwise. -/
lemma cubeTerm_smul (ψ : AddChar (ZMod P) ℂ) (C : ZMod P) {x y : ZMod P} (hx : x ≠ 0)
    (hy : y ≠ 0) (a b : Fin 4 → ZMod P) :
    cubeTerm ψ C x y (x • a) (y • b) =
      if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0 := by
  split_ifs with hab
  · obtain ⟨ha, hb⟩ := hab
    unfold cubeTerm
    simp_rw [vertex_smul]
    have hK : ∀ I J : Finset (Fin 4),
        conjPow (I.card + J.card) (K ψ C (x * alpha a I) (y * alpha b J)) =
          ψ ((-1) ^ (I.card + J.card) * (C / (x * alpha a I * (y * alpha b J)))) := by
      intro I J
      have hne : x * alpha a I * (y * alpha b J) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx (ha I)) (mul_ne_zero hy (hb J))
      rw [K]
      simp only [hne, ↓reduceIte]
      rw [conjPow_addChar]
    simp_rw [hK, ← addChar_sum]
    rw [alternating_sum]
  · rw [not_and_or] at hab
    rcases hab with ha | hb
    · obtain ⟨I, hI⟩ : ∃ I, alpha a I = 0 := by simpa [Good] using ha
      refine cubeTerm_eq_zero_of I ∅ ?_
      rw [vertex_smul x a I, hI, mul_zero]
      exact K_zero_left ψ C _
    · obtain ⟨J, hJ⟩ : ∃ J, alpha b J = 0 := by simpa [Good] using hb
      refine cubeTerm_eq_zero_of ∅ J ?_
      rw [vertex_smul y b J, hJ, mul_zero]
      exact K_zero_right ψ C _

/-! ## The character sum over `x, y ≠ 0` -/

/-- `∑_{t ≠ 0} ψ(t) = -1` for nontrivial `ψ`. -/
lemma sum_units_eq_neg_one {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) :
    ∑ t ∈ univ.erase (0 : ZMod P), ψ t = -1 := by
  have h := add_sum_erase (univ : Finset (ZMod P)) (fun t => ψ t) (mem_univ 0)
  rw [AddChar.sum_eq_zero_of_ne_one hψ, AddChar.map_zero_eq_one] at h
  linear_combination h

/-- For `c, y ≠ 0`, `∑_{x ≠ 0} ψ(c/(x y)) = -1`. -/
lemma sum_units_inv {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) {c y : ZMod P} (hc : c ≠ 0)
    (hy : y ≠ 0) : ∑ x ∈ univ.erase (0 : ZMod P), ψ (c / (x * y)) = -1 := by
  rw [← sum_units_eq_neg_one hψ]
  refine sum_nbij' (fun x => c / (x * y)) (fun t => c / (t * y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx ⊢
    exact div_ne_zero hc (mul_ne_zero hx hy)
  · intro t ht
    simp only [mem_erase, mem_univ, and_true] at ht ⊢
    exact div_ne_zero hc (mul_ne_zero ht hy)
  · intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx
    field_simp
  · intro t ht
    simp only [mem_erase, mem_univ, and_true] at ht
    field_simp
  · intro x _
    rfl

/-- The mean over `x, y ≠ 0`: `-(P-1)` if `c ≠ 0`. -/
lemma sum_units_units_ne {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) {c : ZMod P} (hc : c ≠ 0) :
    ∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P), ψ (c / (x * y)) =
      -((P : ℂ) - 1) := by
  rw [sum_comm]
  have : ∀ y ∈ univ.erase (0 : ZMod P), ∑ x ∈ univ.erase (0 : ZMod P), ψ (c / (x * y)) = -1 :=
    fun y hy => sum_units_inv hψ hc (ne_of_mem_erase hy)
  rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have h1 : 1 ≤ P := hP.out.one_lt.le
  simp [Nat.cast_sub h1]

/-- The absolute value of the inner sum is at most `P` if `c ≠ 0` and `P²` in any case. -/
lemma norm_sum_units_units_le {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) (c : ZMod P) :
    ‖∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P), ψ (c / (x * y))‖ ≤
      if c = 0 then (P : ℝ) ^ 2 else P := by
  split_ifs with hc
  · calc _ ≤ ∑ x ∈ univ.erase (0 : ZMod P), ‖∑ y ∈ univ.erase (0 : ZMod P), ψ (c / (x * y))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P), ‖ψ (c / (x * y))‖ :=
          sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P), (1 : ℝ) := by
          simp [AddChar.norm_apply]
      _ ≤ ∑ x : ZMod P, ∑ y : ZMod P, (1 : ℝ) := by
          refine (sum_le_sum fun _ _ => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => zero_le_one
      _ = (P : ℝ) ^ 2 := by simp [ZMod.card, sq]
  · rw [sum_units_units_ne hψ hc, norm_neg]
    have h1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.out.one_lt.le
    have : ((P : ℂ) - 1) = (((P : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-! ## The polynomial `N` and the Schwartz–Zippel bound -/

open MvPolynomial in
/-- `N = ∑_S (-1)^{|S|} ∏_{T ≠ S} (1 + ∑_{i∈T} X_i)`, the numerator of `B` after clearing
denominators. -/
noncomputable def Npoly (P : ℕ) : MvPolynomial (Fin 4) (ZMod P) :=
  ∑ S : Finset (Fin 4), C ((-1) ^ S.card) *
    ∏ T ∈ (univ : Finset (Finset (Fin 4))).erase S, (1 + ∑ i ∈ T, X i)

open MvPolynomial in
lemma eval_Npoly (a : Fin 4 → ZMod P) :
    eval a (Npoly P) = ∑ S : Finset (Fin 4), (-1) ^ S.card *
      ∏ T ∈ (univ : Finset (Finset (Fin 4))).erase S, alpha a T := by
  simp [Npoly, alpha, map_sum, map_prod]

open MvPolynomial in
lemma totalDegree_Npoly_le : (Npoly P).totalDegree ≤ 15 := by
  unfold Npoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hlin : ∀ T : Finset (Fin 4), (1 + ∑ i ∈ T, X i : MvPolynomial (Fin 4) (ZMod P)).totalDegree
      ≤ 1 := by
    intro T
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    rw [totalDegree_X]
  calc ∑ T ∈ (univ : Finset (Finset (Fin 4))).erase S,
        (1 + ∑ i ∈ T, X i : MvPolynomial (Fin 4) (ZMod P)).totalDegree
      ≤ ∑ T ∈ (univ : Finset (Finset (Fin 4))).erase S, 1 := sum_le_sum fun T _ => hlin T
    _ = 15 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]
        rfl

/-- The integer value `N(1,1,1,1) = 2¹² · 3⁶`. -/
lemma Npoly_ones_int :
    ∑ S : Finset (Fin 4), (-1 : ℤ) ^ S.card *
      ∏ T ∈ (univ : Finset (Finset (Fin 4))).erase S, (1 + (T.card : ℤ)) = 2 ^ 12 * 3 ^ 6 := by
  decide +kernel

open MvPolynomial in
lemma eval_Npoly_ones : eval (fun _ => (1 : ZMod P)) (Npoly P) = 2 ^ 12 * 3 ^ 6 := by
  rw [eval_Npoly]
  have h := congrArg (fun z : ℤ => (z : ZMod P)) Npoly_ones_int
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod,
    Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at h
  rw [← h]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  refine prod_congr rfl fun T _ => ?_
  simp [alpha]

lemma two_pow_mul_three_pow_ne_zero (hP3 : 3 < P) : (2 ^ 12 * 3 ^ 6 : ZMod P) ≠ 0 := by
  intro h
  have h' : ((2 ^ 12 * 3 ^ 6 : ℕ) : ZMod P) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hp := hP.out
  rcases (Nat.Prime.dvd_mul hp).mp h' with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2)
    omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3)
    omega

lemma Npoly_ne_zero (hP3 : 3 < P) : Npoly P ≠ 0 := by
  intro h
  have := eval_Npoly_ones (P := P)
  rw [h, map_zero] at this
  exact two_pow_mul_three_pow_ne_zero hP3 this.symm

/-- On good inputs, `B(a) ∏_T α_T(a) = N(a)`. -/
lemma Bsum_mul_prod {a : Fin 4 → ZMod P} (ha : Good a) :
    Bsum a * ∏ T : Finset (Fin 4), alpha a T = MvPolynomial.eval a (Npoly P) := by
  rw [eval_Npoly, Bsum, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_prod_erase univ (alpha a) (mem_univ S)]
  field_simp [ha S]

/-- Schwartz–Zippel: `N` has at most `15 P³` zeros in `𝔽_P⁴`. -/
lemma card_zeros_Npoly_le (hP3 : 3 < P) :
    #{a : Fin 4 → ZMod P | MvPolynomial.eval a (Npoly P) = 0} ≤ 15 * P ^ 3 := by
  have h := MvPolynomial.schwartz_zippel_totalDegree (Npoly_ne_zero hP3)
    (univ : Finset (ZMod P))
  rw [Fintype.piFinset_univ, card_univ, ZMod.card] at h
  have hPpos : (0 : ℚ≥0) < P := by exact_mod_cast hP.out.pos
  rw [div_le_div_iff₀ (by positivity) hPpos] at h
  have hdeg : ((Npoly P).totalDegree : ℚ≥0) ≤ 15 := by exact_mod_cast totalDegree_Npoly_le
  have h2 : (#{a : Fin 4 → ZMod P | MvPolynomial.eval a (Npoly P) = 0} : ℚ≥0) * P ≤
      15 * P ^ 3 * P := by
    calc _ ≤ ((Npoly P).totalDegree : ℚ≥0) * P ^ 4 := h
      _ ≤ 15 * P ^ 4 := by gcongr
      _ = 15 * P ^ 3 * P := by ring
  have h3 := le_of_mul_le_mul_right h2 hPpos
  exact_mod_cast h3

/-- The number of good `a` with `B(a) = 0` is at most `15 P³`. -/
lemma card_bad_le (hP3 : 3 < P) :
    #{a : Fin 4 → ZMod P | Good a ∧ Bsum a = 0} ≤ 15 * P ^ 3 := by
  classical
  refine le_trans (card_le_card fun a ha => ?_) (card_zeros_Npoly_le hP3)
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  rw [← Bsum_mul_prod ha.1, ha.2, zero_mul]

/-! ## Reorganizing the cube sum -/

lemma sum_smul_reindex {f : (Fin 4 → ZMod P) → ℂ} {x : ZMod P} (hx : x ≠ 0) :
    ∑ u : Fin 4 → ZMod P, f u = ∑ a : Fin 4 → ZMod P, f (x • a) := by
  refine (Fintype.sum_bijective (fun a => x • a) ?_ _ _ fun _ => rfl).symm
  constructor
  · intro a b hab
    funext i
    have := congrFun hab i
    simpa [hx] using this
  · intro u
    refine ⟨x⁻¹ • u, ?_⟩
    funext i
    simp [hx]

/-- The cube sum equals `∑_{a, b good} ∑_{x, y ≠ 0} ψ(C B(a) B(b) / (x y))`. -/
lemma cubeSum_eq (ψ : AddChar (ZMod P) ℂ) (C : ZMod P) :
    cubeSum ψ C = ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P,
      if Good a ∧ Good b then
        ∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P),
          ψ (C * Bsum a * Bsum b / (x * y))
      else 0 := by
  classical
  unfold cubeSum
  -- restrict to `x ≠ 0` and `y ≠ 0`
  rw [← sum_subset (erase_subset 0 univ) (fun x _ hx => by
    have : x = 0 := by simpa using hx
    subst this; simp [cubeTerm_x_zero])]
  have hy : ∀ x : ZMod P, ∑ y : ZMod P, ∑ u : Fin 4 → ZMod P, ∑ v : Fin 4 → ZMod P,
      cubeTerm ψ C x y u v = ∑ y ∈ univ.erase (0 : ZMod P), ∑ u : Fin 4 → ZMod P,
        ∑ v : Fin 4 → ZMod P, cubeTerm ψ C x y u v := by
    intro x
    refine (sum_subset (erase_subset 0 univ) fun y _ hy => ?_).symm
    have : y = 0 := by simpa using hy
    subst this; simp [cubeTerm_y_zero]
  simp_rw [hy]
  -- substitute `u = x a` and `v = y b`
  have hsub : ∀ x ∈ univ.erase (0 : ZMod P), ∀ y ∈ univ.erase (0 : ZMod P),
      ∑ u : Fin 4 → ZMod P, ∑ v : Fin 4 → ZMod P, cubeTerm ψ C x y u v =
        ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P,
          if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0 := by
    intro x hx y hy
    have hx' := ne_of_mem_erase hx
    have hy' := ne_of_mem_erase hy
    rw [sum_smul_reindex hx']
    refine sum_congr rfl fun a _ => ?_
    rw [sum_smul_reindex hy']
    exact sum_congr rfl fun b _ => cubeTerm_smul ψ C hx' hy' a b
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => hsub x hx y hy]
  -- move the sums over `a, b` outside
  set E := univ.erase (0 : ZMod P)
  calc ∑ x ∈ E, ∑ y ∈ E, ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P,
        (if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0)
      = ∑ x ∈ E, ∑ a : Fin 4 → ZMod P, ∑ y ∈ E, ∑ b : Fin 4 → ZMod P,
        (if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0) :=
          sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a : Fin 4 → ZMod P, ∑ x ∈ E, ∑ y ∈ E, ∑ b : Fin 4 → ZMod P,
        (if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0) := sum_comm
    _ = ∑ a : Fin 4 → ZMod P, ∑ x ∈ E, ∑ b : Fin 4 → ZMod P, ∑ y ∈ E,
        (if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P, ∑ x ∈ E, ∑ y ∈ E,
        (if Good a ∧ Good b then ψ (C * Bsum a * Bsum b / (x * y)) else 0) :=
          sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        split_ifs <;> simp

/-! ## The bound -/

lemma card_fun : Fintype.card (Fin 4 → ZMod P) = P ^ 4 := by
  simp [ZMod.card]

lemma pointwise_bound {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) {C : ZMod P} (hC : C ≠ 0)
    (a b : Fin 4 → ZMod P) :
    ‖if Good a ∧ Good b then
        ∑ x ∈ univ.erase (0 : ZMod P), ∑ y ∈ univ.erase (0 : ZMod P),
          ψ (C * Bsum a * Bsum b / (x * y))
      else 0‖ ≤
      (P : ℝ) + (if Good a ∧ Bsum a = 0 then (P : ℝ) ^ 2 else 0) +
        (if Good b ∧ Bsum b = 0 then (P : ℝ) ^ 2 else 0) := by
  have hP0 : (0 : ℝ) ≤ P := by positivity
  set A : ℝ := if Good a ∧ Bsum a = 0 then (P : ℝ) ^ 2 else 0 with hAdef
  set B : ℝ := if Good b ∧ Bsum b = 0 then (P : ℝ) ^ 2 else 0 with hBdef
  have hA : 0 ≤ A := by rw [hAdef]; split_ifs <;> positivity
  have hB : 0 ≤ B := by rw [hBdef]; split_ifs <;> positivity
  have hA2 : Good a ∧ Bsum a = 0 → A = (P : ℝ) ^ 2 := fun h => by rw [hAdef]; simp [h]
  have hB2 : Good b ∧ Bsum b = 0 → B = (P : ℝ) ^ 2 := fun h => by rw [hBdef]; simp [h]
  by_cases hab : Good a ∧ Good b
  · simp only [hab, and_self, ↓reduceIte]
    refine (norm_sum_units_units_le hψ _).trans ?_
    by_cases hc : C * Bsum a * Bsum b = 0
    · simp only [hc, ↓reduceIte]
      rcases mul_eq_zero.mp hc with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exact absurd h3 hC
        · rw [hA2 ⟨hab.1, h4⟩]; linarith
      · rw [hB2 ⟨hab.2, h2⟩]; linarith
    · simp only [hc, ↓reduceIte]; linarith
  · simp only [hab, ↓reduceIte, norm_zero]; linarith

/-- **Lemma 4.1**, unnormalized form: for a prime `P > 3`, `C ≠ 0` and a nontrivial additive
character `ψ` of `𝔽_P`, the cube sum over the `P^{10}` tuples `(x, y, u, v)` has absolute value
at most `31 P⁹`. -/
theorem norm_cubeSum_le (hP3 : 3 < P) {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) {C : ZMod P}
    (hC : C ≠ 0) : ‖cubeSum ψ C‖ ≤ 31 * (P : ℝ) ^ 9 := by
  classical
  set f : (Fin 4 → ZMod P) → ℝ := fun a => if Good a ∧ Bsum a = 0 then (P : ℝ) ^ 2 else 0
  have hf : ∑ a, f a = (#{a : Fin 4 → ZMod P | Good a ∧ Bsum a = 0} : ℝ) * (P : ℝ) ^ 2 := by
    simp only [f]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcard : (#{a : Fin 4 → ZMod P | Good a ∧ Bsum a = 0} : ℝ) ≤ 15 * (P : ℝ) ^ 3 := by
    exact_mod_cast card_bad_le hP3
  have hU : (#(univ : Finset (Fin 4 → ZMod P)) : ℝ) = (P : ℝ) ^ 4 := by
    rw [card_univ, card_fun]; push_cast; ring
  rw [cubeSum_eq]
  calc _ ≤ ∑ a : Fin 4 → ZMod P, ‖∑ b : Fin 4 → ZMod P, _‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P, ‖_‖ :=
        sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ a : Fin 4 → ZMod P, ∑ b : Fin 4 → ZMod P, ((P : ℝ) + f a + f b) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => pointwise_bound hψ hC a b
    _ = (P : ℝ) ^ 4 * (P : ℝ) ^ 4 * P + (P : ℝ) ^ 4 * ∑ a, f a + (P : ℝ) ^ 4 * ∑ b, f b := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hU, ← mul_sum]
        ring
    _ ≤ (P : ℝ) ^ 4 * (P : ℝ) ^ 4 * P + (P : ℝ) ^ 4 * (15 * (P : ℝ) ^ 3 * (P : ℝ) ^ 2) +
          (P : ℝ) ^ 4 * (15 * (P : ℝ) ^ 3 * (P : ℝ) ^ 2) := by
        rw [hf]
        gcongr
    _ = 31 * (P : ℝ) ^ 9 := by ring

/-- **Lemma 4.1** (normalized form, as in the paper): the average over `x, y ∈ 𝔽_P` and
`u, v ∈ 𝔽_P⁴` of the alternating cube product has absolute value at most `31 / P`. -/
theorem localCalculation (hP3 : 3 < P) {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 1) {C : ZMod P}
    (hC : C ≠ 0) : ‖cubeSum ψ C / (P : ℂ) ^ 10‖ ≤ 31 / (P : ℝ) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.out.pos
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hPpos]
  calc ‖cubeSum ψ C‖ * P ≤ 31 * (P : ℝ) ^ 9 * P := by
        gcongr; exact norm_cubeSum_le hP3 hψ hC
    _ = 31 * (P : ℝ) ^ 10 := by ring

/-- The standard character `e_P(t) = exp(2πi t / P)` is nontrivial. -/
lemma stdAddChar_ne_one : (ZMod.stdAddChar : AddChar (ZMod P) ℂ) ≠ 1 := by
  have h := ZMod.isPrimitive_stdAddChar P
  have h1 : (1 : ZMod P) ≠ 0 := one_ne_zero
  simpa using h h1

/-- **Lemma 4.1** with `K_C(x, y) = e_P(C / (x y))`, exactly as in the paper. -/
theorem localCalculation_eP (hP3 : 3 < P) {C : ZMod P} (hC : C ≠ 0) :
    ‖cubeSum ZMod.stdAddChar C / (P : ℂ) ^ 10‖ ≤ 31 / (P : ℝ) :=
  localCalculation hP3 stdAddChar_ne_one hC

end FixedClass.LocalPhase
