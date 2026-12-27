import Mathlib

/-!
# Exact algebra in Sections 2, 3 and 5

W. Zhou, Hexagon 2612.09480v1.

* **Section 2.**  For a nonzero column `v`, the complements `w` with `det(v, w) = D` are
  exactly `w = t v + D v^⊥ / ‖v‖²` (`complement_param`, `det_complement`).  For a primitive
  integral `v` any two integral complements differ by an integral multiple of `v`
  (`complement_diff`), and if they are congruent modulo `m` with `gcd(v₁, v₂, m) = 1` the
  multiple is divisible by `m` (`complement_diff_mod`).
* **Section 3.**  `det(t e + P u f, A e + B f) = (t B - P u A) det(e, f)` (`det_coords`), the
  formula `z_g = -D / (t X_g)` of (3.3) (`cocycle`) and the phase identity (3.4)
  `z_g - z_{g'} = D (r_g - r_{g'}) / (X_g X_{g'})` (`phase_identity`).
* **Section 5.**  The factorization used to count pairs near a boundary line
  (`boundary_factorization`).

All statements are proved.
-/

namespace FixedClass.Column

/-- `det(v, w) = v₁ w₂ - v₂ w₁` for columns `v = (v₁, v₂)`, `w = (w₁, w₂)`. -/
def det2 {R : Type*} [CommRing R] (v₁ v₂ w₁ w₂ : R) : R := v₁ * w₂ - v₂ * w₁

section Complement

variable {K : Type*} [Field K]

/-- **Section 2.**  If `det(v, w) = D` then `w = t v + D v^⊥ / ‖v‖²` with
`t = ⟨w, v⟩ / ‖v‖²` and `v^⊥ = (-v₂, v₁)`. -/
theorem complement_param {v₁ v₂ w₁ w₂ D : K} (hv : v₁ ^ 2 + v₂ ^ 2 ≠ 0)
    (hD : det2 v₁ v₂ w₁ w₂ = D) :
    let t := (w₁ * v₁ + w₂ * v₂) / (v₁ ^ 2 + v₂ ^ 2)
    w₁ = t * v₁ + D * (-v₂) / (v₁ ^ 2 + v₂ ^ 2) ∧
      w₂ = t * v₂ + D * v₁ / (v₁ ^ 2 + v₂ ^ 2) := by
  intro t
  unfold det2 at hD
  subst hD
  constructor <;> (simp only [t]; field_simp; ring)

/-- Conversely every `t v + D v^⊥ / ‖v‖²` has determinant `D` with `v`. -/
theorem det_complement {v₁ v₂ D : K} (hv : v₁ ^ 2 + v₂ ^ 2 ≠ 0) (t : K) :
    det2 v₁ v₂ (t * v₁ + D * (-v₂) / (v₁ ^ 2 + v₂ ^ 2)) (t * v₂ + D * v₁ / (v₁ ^ 2 + v₂ ^ 2)) =
      D := by
  unfold det2
  field_simp
  ring

end Complement

section Integral

/-- **Section 2.**  For a primitive integral column `v` (i.e. `IsCoprime v₁ v₂`), two integral
complements of the same determinant differ by an integral multiple of `v`. -/
theorem complement_diff {v₁ v₂ w₁ w₂ w₁' w₂' : ℤ} (hv : IsCoprime v₁ v₂)
    (h : det2 v₁ v₂ w₁ w₂ = det2 v₁ v₂ w₁' w₂') :
    ∃ k : ℤ, w₁' - w₁ = k * v₁ ∧ w₂' - w₂ = k * v₂ := by
  obtain ⟨α, β, hαβ⟩ := hv
  unfold det2 at h
  refine ⟨α * (w₁' - w₁) + β * (w₂' - w₂), ?_, ?_⟩
  · linear_combination (-(w₁' - w₁)) * hαβ + β * h
  · linear_combination (-(w₂' - w₂)) * hαβ - α * h

/-- If moreover the two complements are congruent modulo `m` and `gcd(v₁, v₂, m) = 1`, the
multiple is divisible by `m`: the complements in one class modulo `m` differ by multiples of
`m v`. -/
theorem complement_diff_mod {v₁ v₂ m k : ℤ} (hgcd : ∃ α β γ : ℤ, α * v₁ + β * v₂ + γ * m = 1)
    (h₁ : m ∣ k * v₁) (h₂ : m ∣ k * v₂) : m ∣ k := by
  obtain ⟨α, β, γ, h⟩ := hgcd
  have : k = α * (k * v₁) + β * (k * v₂) + (γ * k) * m := by linear_combination (-k) * h
  rw [this]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_left _ _)

end Integral

section ChangeOfBasis

variable {K : Type*} [Field K]

/-- **Section 3.**  For `v = t e + P u f` and `w = A e + B f`,
`det(v, w) = (t B - P u A) det(e, f)`.  With `det(e, f) = 1` this gives `t B ≡ D (mod P)`. -/
theorem det_coords {R : Type*} [CommRing R] (t u P A B e₁ e₂ f₁ f₂ : R) :
    det2 (t * e₁ + P * u * f₁) (t * e₂ + P * u * f₂) (A * e₁ + B * f₁) (A * e₂ + B * f₂) =
      (t * B - P * u * A) * det2 e₁ e₂ f₁ f₂ := by
  unfold det2; ring

/-- **(3.3).**  In `𝔽_P`: if `t B = D` (the determinant condition) and `B + z X_g = 0`
(integrality of `g w + (z/P) g v`), then `z = -D / (t X_g)`. -/
theorem cocycle {t B D z X : K} (htB : t * B = D) (hz : B + z * X = 0) (ht : t ≠ 0)
    (hX : X ≠ 0) : z = -D / (t * X) := by
  rw [eq_div_iff (mul_ne_zero ht hX)]
  linear_combination t * hz - htB

/-- **(3.4)**, the phase identity: with `X_g = u + r_g t`, `X_{g'} = u + r_{g'} t` and
`z = -D/(t X)` for both changes, `z_g - z_{g'} = D (r_g - r_{g'}) / (X_g X_{g'})`. -/
theorem phase_identity {D t u r r' : K} (ht : t ≠ 0) (hX : u + r * t ≠ 0)
    (hX' : u + r' * t ≠ 0) :
    -D / (t * (u + r * t)) - -D / (t * (u + r' * t)) =
      D * (r - r') / ((u + r * t) * (u + r' * t)) := by
  rw [div_sub_div _ _ (mul_ne_zero ht hX) (mul_ne_zero ht hX'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero ht hX) (mul_ne_zero ht hX')) (mul_ne_zero hX hX')]
  ring

end ChangeOfBasis

section Boundary

/-- **Section 5.**  If `x₁ x₄ - x₂ x₃ = ε D` and `b₁ x₁ + b₂ x₂ + b₃ x₃ + b₄ x₄ = l`, then
`(b₁ x₂ + b₃ x₄)(b₁ x₃ + b₂ x₄) = b₁ l x₄ - (b₁ b₄ - b₂ b₃) x₄² - ε b₁² D`.
This is the identity used to count pairs at a fixed value of a linear form. -/
theorem boundary_factorization {R : Type*} [CommRing R] {x₁ x₂ x₃ x₄ b₁ b₂ b₃ b₄ l D ε : R}
    (hdet : x₁ * x₄ - x₂ * x₃ = ε * D) (hl : b₁ * x₁ + b₂ * x₂ + b₃ * x₃ + b₄ * x₄ = l) :
    (b₁ * x₂ + b₃ * x₄) * (b₁ * x₃ + b₂ * x₄) =
      b₁ * l * x₄ - (b₁ * b₄ - b₂ * b₃) * x₄ ^ 2 - ε * b₁ ^ 2 * D := by
  linear_combination b₁ * x₄ * hl - b₁ ^ 2 * hdet

end Boundary

end FixedClass.Column
