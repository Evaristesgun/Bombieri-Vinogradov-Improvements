import Mathlib

/-!
# Roots of a monic quadratic modulo a prime power

W. Zhou, Hexagon 2612.09480v1.  Lemma 6.3 and Lemma 8.1 both use the following fact:

> A monic quadratic modulo `r^k` has at most two root classes modulo `r^{⌈k/2⌉}`.

The paper argues by Lagrange interpolation at three roots.  We give a shorter proof that also
covers `r = 2`, as the paper notes is needed in Lemma 8.1: for `f(x) = x² + b x + e`,
`f(x) - f(y) = (x - y)(x + y + b)`; if `x₁, x₂, x₃` are roots in three distinct classes modulo
`r^c`, `c = ⌈k/2⌉`, then `r^{k-c+1}` divides both `x₁ + x₂ + b` and `x₁ + x₃ + b`, hence
`x₂ - x₃`, and `k - c + 1 ≥ c`.

Both a "three roots" form (`two_of_three_roots`) and a counting form (`card_root_classes_le_two`)
are proved.
-/

namespace FixedClass.QuadraticRoots

variable {r : ℕ} [hr : Fact r.Prime]

/-- If `r^k ∣ a b` and `r^c ∤ a` with `c ≤ k`, then `r^{k-c+1} ∣ b`. -/
theorem pow_dvd_of_pow_dvd_mul {a b : ℤ} {k c : ℕ} (hck : c ≤ k)
    (hab : (r : ℤ) ^ k ∣ a * b) (ha : ¬ (r : ℤ) ^ c ∣ a) : (r : ℤ) ^ (k - c + 1) ∣ b := by
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb]; exact dvd_zero _
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  rw [padicValInt_dvd_iff] at hab ha ⊢
  push Not at ha
  rcases hab with h | h
  · exact absurd h (mul_ne_zero ha0 hb)
  right
  rw [padicValInt.mul ha0 hb] at h
  have := ha.2
  omega

/-- `f(x) - f(y) = (x - y)(x + y + b)` for `f(x) = x² + b x + e`. -/
theorem quad_sub (b e x y : ℤ) :
    (x ^ 2 + b * x + e) - (y ^ 2 + b * y + e) = (x - y) * (x + y + b) := by ring

/-- **Three roots.**  If `x₁, x₂, x₃` are roots of the monic quadratic `x² + b x + e` modulo
`r^k` and `c = ⌈k/2⌉`, then two of them are congruent modulo `r^c`. -/
theorem two_of_three_roots {b e x₁ x₂ x₃ : ℤ} {k : ℕ}
    (h₁ : (r : ℤ) ^ k ∣ x₁ ^ 2 + b * x₁ + e) (h₂ : (r : ℤ) ^ k ∣ x₂ ^ 2 + b * x₂ + e)
    (h₃ : (r : ℤ) ^ k ∣ x₃ ^ 2 + b * x₃ + e) :
    (r : ℤ) ^ ((k + 1) / 2) ∣ x₁ - x₂ ∨ (r : ℤ) ^ ((k + 1) / 2) ∣ x₁ - x₃ ∨
      (r : ℤ) ^ ((k + 1) / 2) ∣ x₂ - x₃ := by
  set c := (k + 1) / 2 with hc
  by_contra hcon
  push Not at hcon
  obtain ⟨n12, n13, n23⟩ := hcon
  have hck : c ≤ k := by omega
  have d12 : (r : ℤ) ^ k ∣ (x₁ - x₂) * (x₁ + x₂ + b) := by
    rw [← quad_sub b e]; exact dvd_sub h₁ h₂
  have d13 : (r : ℤ) ^ k ∣ (x₁ - x₃) * (x₁ + x₃ + b) := by
    rw [← quad_sub b e]; exact dvd_sub h₁ h₃
  have e12 := pow_dvd_of_pow_dvd_mul hck d12 n12
  have e13 := pow_dvd_of_pow_dvd_mul hck d13 n13
  have e23 : (r : ℤ) ^ (k - c + 1) ∣ x₂ - x₃ := by
    have : x₂ - x₃ = (x₁ + x₂ + b) - (x₁ + x₃ + b) := by ring
    rw [this]; exact dvd_sub e12 e13
  exact n23 ((pow_dvd_pow (r : ℤ) (by omega : c ≤ k - c + 1)).trans e23)

/-- **Counting form.**  The roots in `[0, r^k)` of a monic quadratic modulo `r^k` occupy at most
two residue classes modulo `r^{⌈k/2⌉}`. -/
theorem card_root_classes_le_two (b e : ℤ) (k : ℕ) :
    (((Finset.range (r ^ k)).filter (fun x : ℕ => (r : ℤ) ^ k ∣ (x : ℤ) ^ 2 + b * x + e)).image
      (fun x : ℕ => (x : ZMod (r ^ ((k + 1) / 2))))).card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  rw [Finset.two_lt_card] at hcon
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩ := hcon
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂ hy₃
  obtain ⟨x₁, ⟨-, hx₁⟩, rfl⟩ := hy₁
  obtain ⟨x₂, ⟨-, hx₂⟩, rfl⟩ := hy₂
  obtain ⟨x₃, ⟨-, hx₃⟩, rfl⟩ := hy₃
  have key := two_of_three_roots hx₁ hx₂ hx₃
  have cast_eq : ∀ u v : ℕ, (r : ℤ) ^ ((k + 1) / 2) ∣ (u : ℤ) - v →
      (u : ZMod (r ^ ((k + 1) / 2))) = v := by
    intro u v huv
    rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod _) v,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    have : (v : ℤ) - u = -((u : ℤ) - v) := by ring
    rw [this, dvd_neg]
    exact_mod_cast huv
  rcases key with h | h | h
  · exact h12 (cast_eq _ _ h)
  · exact h13 (cast_eq _ _ h)
  · exact h23 (cast_eq _ _ h)

end FixedClass.QuadraticRoots
