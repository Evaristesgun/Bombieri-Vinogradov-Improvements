import Mathlib

/-!
# The Fourier identities of Section 7

W. Zhou, Hexagon 2612.09480v1, Section 7 (proof of Proposition 7.1).

On `ℤ/Nℤ` (in the paper `N = p` is prime, but nothing here needs that) we use the normalized
transform `f̂(ξ) = 𝔼_x f(x) e_N(-x ξ)`.  We prove:

* `u2_identity`: `𝔼_{x,h₁,h₂} f₀(x) \bar f₁(x+h₁) \bar f₂(x+h₂) f₃(x+h₁+h₂) = ∑_ξ f̂₀ \bar{f̂₁} \bar{f̂₂} f̂₃`,
  and in particular `‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴` (`gowersU2_eq`);
* `cubic_fourier`, the exact identity (7.1):
  `𝒰(C; F) = 𝔼_h ∑_ξ Â_h(ξ) \bar{B̂_h(ξ)} |B̂_h(ξ)|²` with `A_h(x) = C(x) \bar F(x+h)`,
  `B_h(x) = F(x) \bar F(x+h)`;
* `fixed_frequency`, the identity in (7.2):
  `𝔼_h |B̂_h(ζ)|² = ∑_α |F̂(α)|² |F̂(α - ζ)|²`, and `fixed_frequency_le`: this is at most
  `‖F‖_{U²}⁴`;
* `anticollision`, the bound (7.3): if `|B̂_h(ξ(h))| ≥ Δ` for `h ∈ 𝓗`, then for every `ζ`,
  `ℙ_h(h ∈ 𝓗, ξ(h) = ζ) ≤ ‖F‖_{U²}⁴ / Δ²`.

All statements are proved.  The combinatorial part of Proposition 7.1 (Section 6 and the graph
argument) is not formalized.
-/

open Finset ComplexConjugate

namespace FixedClass.Fourier

variable {N : ℕ} [NeZero N]

/-! ## Characters and the transform -/

/-- `e_N(t) = exp(2πi t / N)`. -/
noncomputable def e (t : ZMod N) : ℂ := ZMod.stdAddChar t

lemma e_add (a b : ZMod N) : e (a + b) = e a * e b := AddChar.map_add_eq_mul _ a b

lemma e_zero : e (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

lemma conj_e (a : ZMod N) : conj (e a) = e (-a) := (AddChar.map_neg_eq_conj _ a).symm

lemma norm_e (a : ZMod N) : ‖e a‖ = 1 := AddChar.norm_apply _ a

/-- Orthogonality: `∑_ξ e(ξ t) = N · 1_{t = 0}`. -/
lemma orth (t : ZMod N) : ∑ ξ : ZMod N, e (ξ * t) = if t = 0 then (N : ℂ) else 0 := by
  unfold e
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- The unnormalized transform `F̃(ξ) = ∑_x f(x) e(-x ξ)`. -/
noncomputable def ft (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ := ∑ x, f x * e (-(x * ξ))

/-- The normalized transform `f̂(ξ) = 𝔼_x f(x) e(-x ξ)`. -/
noncomputable def fhat (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ := (N : ℂ)⁻¹ * ft f ξ

lemma conj_ft (f : ZMod N → ℂ) (ξ : ZMod N) : conj (ft f ξ) = ∑ x, conj (f x) * e (x * ξ) := by
  simp [ft, map_sum, conj_e]

/-- Fourier inversion: `∑_ξ F̃(ξ) e(y ξ) = N f(y)`. -/
lemma inversion (f : ZMod N → ℂ) (y : ZMod N) : ∑ ξ, ft f ξ * e (y * ξ) = N * f y := by
  simp only [ft, sum_mul]
  rw [sum_comm]
  have : ∀ x : ZMod N, ∑ ξ : ZMod N, f x * e (-(x * ξ)) * e (y * ξ) =
      f x * (if y - x = 0 then (N : ℂ) else 0) := by
    intro x
    rw [← orth, mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [mul_assoc, ← e_add]
    congr 2
    ring
  rw [sum_congr rfl fun x _ => this x]
  simp only [mul_ite, mul_zero, sub_eq_zero]
  rw [sum_ite_eq]
  simp [mul_comm]

/-! ## The `U²` identity -/

/-- Translation invariance in the form used below. -/
lemma sum_translate (x : ZMod N) (g : ZMod N → ℂ) : ∑ h, g (x + h) = ∑ b, g b :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

/-- **The `U²` identity**, unnormalized:
`∑_ξ F̃₀ \bar{F̃₁} \bar{F̃₂} F̃₃ = N ∑_{x,h₁,h₂} f₀(x) \bar f₁(x+h₁) \bar f₂(x+h₂) f₃(x+h₁+h₂)`. -/
theorem u2_identity_unnorm (f₀ f₁ f₂ f₃ : ZMod N → ℂ) :
    ∑ ξ, ft f₀ ξ * conj (ft f₁ ξ) * conj (ft f₂ ξ) * ft f₃ ξ =
      N * ∑ x, ∑ h₁, ∑ h₂, f₀ x * conj (f₁ (x + h₁)) * conj (f₂ (x + h₂)) * f₃ (x + h₁ + h₂) := by
  -- substitute `b = x + h₁`, `c = x + h₂`
  have hsub : ∀ x : ZMod N, ∑ h₁, ∑ h₂, f₀ x * conj (f₁ (x + h₁)) * conj (f₂ (x + h₂)) *
      f₃ (x + h₁ + h₂) = ∑ b, ∑ c, f₀ x * conj (f₁ b) * conj (f₂ c) * f₃ (b + c - x) := by
    intro x
    rw [← sum_translate x (fun b => ∑ c, f₀ x * conj (f₁ b) * conj (f₂ c) * f₃ (b + c - x))]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [← sum_translate x (fun c => f₀ x * conj (f₁ (x + h₁)) * conj (f₂ c) *
      f₃ (x + h₁ + c - x))]
    refine sum_congr rfl fun h₂ _ => ?_
    congr 2
    ring
  simp_rw [hsub]
  -- insert Fourier inversion for `f₃`
  have hinv : ∀ x b c : ZMod N, (N : ℂ) * (f₀ x * conj (f₁ b) * conj (f₂ c) * f₃ (b + c - x)) =
      ∑ ξ, ft f₃ ξ * ((f₀ x * e (-(x * ξ))) * (conj (f₁ b) * e (b * ξ)) *
        (conj (f₂ c) * e (c * ξ))) := by
    intro x b c
    have h := inversion f₃ (b + c - x)
    have he : ∀ ξ : ZMod N, e ((b + c - x) * ξ) = e (-(x * ξ)) * e (b * ξ) * e (c * ξ) := by
      intro ξ; rw [← e_add, ← e_add]; congr 1; ring
    calc (N : ℂ) * (f₀ x * conj (f₁ b) * conj (f₂ c) * f₃ (b + c - x))
        = (f₀ x * conj (f₁ b) * conj (f₂ c)) * ((N : ℂ) * f₃ (b + c - x)) := by ring
      _ = (f₀ x * conj (f₁ b) * conj (f₂ c)) * ∑ ξ, ft f₃ ξ * e ((b + c - x) * ξ) := by rw [h]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun ξ _ => ?_
        rw [he]; ring
  rw [mul_sum]
  simp_rw [mul_sum, hinv]
  -- expand the left side into the same quadruple sum
  have hfac : ∀ ξ : ZMod N, ft f₀ ξ * conj (ft f₁ ξ) * conj (ft f₂ ξ) * ft f₃ ξ =
      ft f₃ ξ * (ft f₀ ξ * conj (ft f₁ ξ) * conj (ft f₂ ξ)) := fun ξ => by ring
  have hexp : ∀ ξ : ZMod N, ft f₀ ξ * conj (ft f₁ ξ) * conj (ft f₂ ξ) =
      ∑ x, ∑ b, ∑ c, (f₀ x * e (-(x * ξ))) * (conj (f₁ b) * e (b * ξ)) *
        (conj (f₂ c) * e (c * ξ)) := by
    intro ξ
    rw [conj_ft, conj_ft]
    simp only [ft]
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul_sum]
  simp_rw [hfac, hexp, mul_sum]
  -- reorder `∑_ξ ∑_x ∑_b ∑_c` into `∑_x ∑_b ∑_c ∑_ξ`
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

/-- **The `U²` identity** (normalized):
`𝔼_{x,h₁,h₂} f₀(x) ar f₁(x+h₁) ar f₂(x+h₂) f₃(x+h₁+h₂) = ∑_ξ f̂₀ ar{f̂₁} ar{f̂₂} f̂₃`. -/
theorem u2_identity (f₀ f₁ f₂ f₃ : ZMod N → ℂ) :
    (N : ℂ)⁻¹ ^ 3 * ∑ x, ∑ h₁, ∑ h₂, f₀ x * conj (f₁ (x + h₁)) * conj (f₂ (x + h₂)) *
        f₃ (x + h₁ + h₂) =
      ∑ ξ, fhat f₀ ξ * conj (fhat f₁ ξ) * conj (fhat f₂ ξ) * fhat f₃ ξ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := u2_identity_unnorm f₀ f₁ f₂ f₃
  simp only [fhat, map_mul, map_inv₀, Complex.conj_natCast]
  have : ∀ ξ, (N : ℂ)⁻¹ * ft f₀ ξ * ((N : ℂ)⁻¹ * conj (ft f₁ ξ)) * ((N : ℂ)⁻¹ * conj (ft f₂ ξ)) *
      ((N : ℂ)⁻¹ * ft f₃ ξ) =
      (N : ℂ)⁻¹ ^ 4 * (ft f₀ ξ * conj (ft f₁ ξ) * conj (ft f₂ ξ) * ft f₃ ξ) := by
    intro ξ; ring
  simp_rw [this]
  rw [← mul_sum, h]
  field_simp

/-- `‖f‖_{U²}⁴ := 𝔼_{x,h₁,h₂} f(x) ar f(x+h₁) ar f(x+h₂) f(x+h₁+h₂)`. -/
noncomputable def gowersU2pow4 (f : ZMod N → ℂ) : ℂ :=
  (N : ℂ)⁻¹ ^ 3 * ∑ x, ∑ h₁, ∑ h₂, f x * conj (f (x + h₁)) * conj (f (x + h₂)) * f (x + h₁ + h₂)

/-- **`‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴`** (Section 1.4). -/
theorem gowersU2_eq (f : ZMod N → ℂ) :
    gowersU2pow4 f = ∑ ξ, ((‖fhat f ξ‖ ^ 4 : ℝ) : ℂ) := by
  rw [gowersU2pow4, u2_identity]
  refine sum_congr rfl fun ξ _ => ?_
  have h : fhat f ξ * conj (fhat f ξ) = ((‖fhat f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  calc fhat f ξ * conj (fhat f ξ) * conj (fhat f ξ) * fhat f ξ
      = (fhat f ξ * conj (fhat f ξ)) * (fhat f ξ * conj (fhat f ξ)) := by ring
    _ = _ := by rw [h]; push_cast; ring

/-! ## The mixed cube and (7.1) -/

/-- `𝒰(C; F) = 𝔼_{x,h₁,h₂,h₃} C(x) ∏_{ω ≠ 0} 𝒞^{|ω|} F(x + ω·h)`. -/
noncomputable def mixedCube (C F : ZMod N → ℂ) : ℂ :=
  (N : ℂ)⁻¹ ^ 4 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃,
    C x * conj (F (x + h₁)) * conj (F (x + h₂)) * F (x + h₁ + h₂) *
      conj (F (x + h₃)) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * conj (F (x + h₁ + h₂ + h₃))

/-- `A_h(x) = C(x) \bar F(x+h)`. -/
noncomputable def Afun (C F : ZMod N → ℂ) (h x : ZMod N) : ℂ := C x * conj (F (x + h))

/-- `B_h(x) = F(x) \bar F(x+h)`. -/
noncomputable def Bfun (F : ZMod N → ℂ) (h x : ZMod N) : ℂ := F x * conj (F (x + h))

/-- `𝒰(F; F) = ‖F‖_{U³}⁸` in the paper's notation: `mixedCube F F` is the `U³` cube average. -/
lemma sum4_comm (T : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    ∑ x, ∑ a, ∑ b, ∑ c, T x a b c = ∑ c, ∑ x, ∑ a, ∑ b, T x a b c := by
  calc ∑ x, ∑ a, ∑ b, ∑ c, T x a b c = ∑ x, ∑ a, ∑ c, ∑ b, T x a b c :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ c, ∑ a, ∑ b, T x a b c := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ x, ∑ a, ∑ b, T x a b c := sum_comm

lemma mul_conj_eq_normSq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- **The identity (7.1)**:
`𝒰(C; F) = 𝔼_h ∑_ξ Â_h(ξ) \bar{B̂_h(ξ)} |B̂_h(ξ)|²`. -/
theorem cubic_fourier (C F : ZMod N → ℂ) :
    mixedCube C F = (N : ℂ)⁻¹ * ∑ h, ∑ ξ, fhat (Afun C F h) ξ * conj (fhat (Bfun F h) ξ) *
      ((‖fhat (Bfun F h) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- regroup the eight vertices
  have hgroup : ∀ x h₁ h₂ h : ZMod N,
      C x * conj (F (x + h₁)) * conj (F (x + h₂)) * F (x + h₁ + h₂) * conj (F (x + h)) *
        F (x + h₁ + h) * F (x + h₂ + h) * conj (F (x + h₁ + h₂ + h)) =
      Afun C F h x * conj (Bfun F h (x + h₁)) * conj (Bfun F h (x + h₂)) *
        Bfun F h (x + h₁ + h₂) := by
    intro x h₁ h₂ h
    simp only [Afun, Bfun, map_mul, Complex.conj_conj]
    ring
  have step1 : mixedCube C F = (N : ℂ)⁻¹ ^ 4 * ∑ x, ∑ h₁, ∑ h₂, ∑ h,
      (Afun C F h x * conj (Bfun F h (x + h₁)) * conj (Bfun F h (x + h₂)) *
        Bfun F h (x + h₁ + h₂)) := by
    unfold mixedCube
    refine congrArg (fun t => (N : ℂ)⁻¹ ^ 4 * t) ?_
    exact sum_congr rfl fun x _ => sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ =>
      sum_congr rfl fun h _ => hgroup x h₁ h₂ h
  have step2 := sum4_comm (N := N) (fun x h₁ h₂ h => Afun C F h x * conj (Bfun F h (x + h₁)) *
    conj (Bfun F h (x + h₂)) * Bfun F h (x + h₁ + h₂))
  rw [step1, step2]
  have hu : ∀ h : ZMod N, ∑ x, ∑ h₁, ∑ h₂, Afun C F h x * conj (Bfun F h (x + h₁)) *
      conj (Bfun F h (x + h₂)) * Bfun F h (x + h₁ + h₂) =
      (N : ℂ) ^ 3 * ∑ ξ, fhat (Afun C F h) ξ * conj (fhat (Bfun F h) ξ) *
        conj (fhat (Bfun F h) ξ) * fhat (Bfun F h) ξ := by
    intro h
    rw [← u2_identity, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN, one_pow, one_mul]
  rw [sum_congr rfl fun h _ => hu h, ← mul_sum, ← mul_assoc]
  have : (N : ℂ)⁻¹ ^ 4 * (N : ℂ) ^ 3 = (N : ℂ)⁻¹ := by field_simp
  rw [this]
  refine congrArg (fun t => (N : ℂ)⁻¹ * t) ?_
  refine sum_congr rfl fun h _ => sum_congr rfl fun ξ _ => ?_
  rw [← mul_conj_eq_normSq]
  ring

/-! ## The fixed-frequency identity (7.2) and the anticollision bound (7.3) -/

/-- Modulation shifts the transform: `(F · e(· ζ))^(α) = F̂(α - ζ)`. -/
lemma fhat_mod (F : ZMod N → ℂ) (ζ α : ZMod N) :
    fhat (fun x => F x * e (x * ζ)) α = fhat F (α - ζ) := by
  unfold fhat ft
  refine congrArg (fun t => (N : ℂ)⁻¹ * t) (sum_congr rfl fun x _ => ?_)
  rw [mul_assoc, ← e_add]
  have : x * ζ + -(x * α) = -(x * (α - ζ)) := by ring
  rw [this]

lemma normSq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- The right side of (7.2) as a cube sum. -/
lemma fixed_frequency_rhs (F : ZMod N → ℂ) (ζ : ZMod N) :
    ∑ α, ((‖fhat F α‖ ^ 2 * ‖fhat F (α - ζ)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ)⁻¹ ^ 3 * ∑ x, ∑ h₁, ∑ h₂, F x * conj (F (x + h₁)) * conj (F (x + h₂)) *
        F (x + h₁ + h₂) * e (h₁ * ζ) := by
  set G : ZMod N → ℂ := fun x => F x * e (x * ζ) with hG
  have hR' : ∀ x h₁ h₂ : ZMod N, F x * conj (F (x + h₁)) * conj (G (x + h₂)) * G (x + h₁ + h₂) =
      F x * conj (F (x + h₁)) * conj (F (x + h₂)) * F (x + h₁ + h₂) * e (h₁ * ζ) := by
    intro x h₁ h₂
    simp only [hG, map_mul, conj_e]
    have : e (-((x + h₂) * ζ)) * e ((x + h₁ + h₂) * ζ) = e (h₁ * ζ) := by
      rw [← e_add]; congr 1; ring
    calc F x * conj (F (x + h₁)) * (conj (F (x + h₂)) * e (-((x + h₂) * ζ))) *
          (F (x + h₁ + h₂) * e ((x + h₁ + h₂) * ζ))
        = F x * conj (F (x + h₁)) * conj (F (x + h₂)) * F (x + h₁ + h₂) *
          (e (-((x + h₂) * ζ)) * e ((x + h₁ + h₂) * ζ)) := by ring
      _ = _ := by rw [this]
  have hsum : ∑ x, ∑ h₁, ∑ h₂, F x * conj (F (x + h₁)) * conj (F (x + h₂)) * F (x + h₁ + h₂) *
      e (h₁ * ζ) = ∑ x, ∑ h₁, ∑ h₂, F x * conj (F (x + h₁)) * conj (G (x + h₂)) *
        G (x + h₁ + h₂) :=
    sum_congr rfl fun x _ => sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ =>
      (hR' x h₁ h₂).symm
  rw [hsum, u2_identity]
  refine sum_congr rfl fun α _ => ?_
  rw [Complex.ofReal_mul, normSq_eq, normSq_eq, ← fhat_mod F ζ α]
  ring

/-- The left side of (7.2) as a cube sum. -/
lemma fixed_frequency_lhs (F : ZMod N → ℂ) (ζ : ZMod N) :
    (N : ℂ)⁻¹ * ∑ h, ((‖fhat (Bfun F h) ζ‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ)⁻¹ ^ 3 * ∑ x, ∑ h₁, ∑ h₂, F x * conj (F (x + h₁)) * conj (F (x + h₂)) *
        F (x + h₁ + h₂) * e (h₁ * ζ) := by
  have hL : ∀ h : ZMod N, ((‖fhat (Bfun F h) ζ‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ)⁻¹ ^ 2 * ∑ x, ∑ y, F x * conj (F (x + h)) * conj (F y) * F (y + h) *
        e ((y - x) * ζ) := by
    intro h
    have hc : conj (ft (Bfun F h) ζ) * ft (Bfun F h) ζ =
        ∑ x, ∑ y, F x * conj (F (x + h)) * conj (F y) * F (y + h) * e ((y - x) * ζ) := by
      rw [conj_ft, ft, sum_mul_sum, sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [Bfun, map_mul, Complex.conj_conj]
      rw [show e ((y - x) * ζ) = e (y * ζ) * e (-(x * ζ)) by rw [← e_add]; congr 1; ring]
      ring
    rw [normSq_eq, fhat, map_mul, map_inv₀, Complex.conj_natCast, ← hc]
    ring
  rw [sum_congr rfl fun h _ => hL h, ← mul_sum, ← mul_assoc,
    show (N : ℂ)⁻¹ * (N : ℂ)⁻¹ ^ 2 = (N : ℂ)⁻¹ ^ 3 by ring]
  refine congrArg (fun t => (N : ℂ)⁻¹ ^ 3 * t) ?_
  -- reorder `∑_h ∑_x ∑_y` to `∑_x ∑_y ∑_h` and put `y = x + h₁`
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, ← sum_translate x]
  refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
  have h1 : x + h₁ - x = h₁ := by ring
  rw [h1]
  ring

/-- **The identity in (7.2)**: `𝔼_h |B̂_h(ζ)|² = ∑_α |F̂(α)|² |F̂(α - ζ)|²`. -/
theorem fixed_frequency (F : ZMod N → ℂ) (ζ : ZMod N) :
    (N : ℝ)⁻¹ * ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 = ∑ α, ‖fhat F α‖ ^ 2 * ‖fhat F (α - ζ)‖ ^ 2 := by
  have h := (fixed_frequency_lhs F ζ).trans (fixed_frequency_rhs F ζ).symm
  have : (((N : ℝ)⁻¹ * ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ α, ‖fhat F α‖ ^ 2 * ‖fhat F (α - ζ)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢
    exact h
  exact_mod_cast this

/-- **The bound in (7.2)**: `𝔼_h |B̂_h(ζ)|² ≤ ∑_α |F̂(α)|⁴ = ‖F‖_{U²}⁴`. -/
theorem fixed_frequency_le (F : ZMod N → ℂ) (ζ : ZMod N) :
    (N : ℝ)⁻¹ * ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 ≤ ∑ α, ‖fhat F α‖ ^ 4 := by
  rw [fixed_frequency]
  have hshift : ∑ α, ‖fhat F (α - ζ)‖ ^ 4 = ∑ α, ‖fhat F α‖ ^ 4 :=
    Fintype.sum_equiv (Equiv.subRight ζ) _ _ fun _ => rfl
  have hamgm : ∀ α, ‖fhat F α‖ ^ 2 * ‖fhat F (α - ζ)‖ ^ 2 ≤
      (‖fhat F α‖ ^ 4 + ‖fhat F (α - ζ)‖ ^ 4) / 2 := by
    intro α
    nlinarith [sq_nonneg (‖fhat F α‖ ^ 2 - ‖fhat F (α - ζ)‖ ^ 2)]
  calc ∑ α, ‖fhat F α‖ ^ 2 * ‖fhat F (α - ζ)‖ ^ 2
      ≤ ∑ α, (‖fhat F α‖ ^ 4 + ‖fhat F (α - ζ)‖ ^ 4) / 2 := sum_le_sum fun α _ => hamgm α
    _ = (∑ α, ‖fhat F α‖ ^ 4 + ∑ α, ‖fhat F (α - ζ)‖ ^ 4) / 2 := by
        rw [← sum_div, sum_add_distrib]
    _ = ∑ α, ‖fhat F α‖ ^ 4 := by rw [hshift]; ring

/-- **The anticollision bound (7.3)**: if the selected frequency `ξ(h)` satisfies
`|B̂_h(ξ(h))| ≥ Δ > 0` for every `h ∈ 𝓗`, then for every `ζ`,
`ℙ_h(h ∈ 𝓗, ξ(h) = ζ) ≤ ‖F‖_{U²}⁴ / Δ²`.  With `‖F‖_{U²} ≤ X^{-u}` and
`Δ = X^{-σ - o(1)}` this is `X^{-4u + 2σ + o(1)}`. -/
theorem anticollision (F : ZMod N → ℂ) (H : Finset (ZMod N)) (sel : ZMod N → ZMod N)
    {Δ : ℝ} (hΔ : 0 < Δ) (hsel : ∀ h ∈ H, Δ ≤ ‖fhat (Bfun F h) (sel h)‖) (ζ : ZMod N) :
    ((H.filter fun h => sel h = ζ).card : ℝ) / N ≤ (∑ α, ‖fhat F α‖ ^ 4) / Δ ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : Δ ^ 2 * ((H.filter fun h => sel h = ζ).card : ℝ) ≤
      ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 := by
    calc Δ ^ 2 * ((H.filter fun h => sel h = ζ).card : ℝ)
        = ∑ h ∈ H.filter (fun h => sel h = ζ), Δ ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ H.filter (fun h => sel h = ζ), ‖fhat (Bfun F h) ζ‖ ^ 2 := by
          refine sum_le_sum fun h hh => ?_
          rw [mem_filter] at hh
          have := hsel h hh.1
          rw [hh.2] at this
          exact pow_le_pow_left₀ hΔ.le this 2
      _ ≤ ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have hff := fixed_frequency_le F ζ
  rw [div_le_div_iff₀ hNpos (by positivity)]
  have : ∑ h, ‖fhat (Bfun F h) ζ‖ ^ 2 ≤ N * ∑ α, ‖fhat F α‖ ^ 4 := by
    rw [inv_mul_le_iff₀ hNpos] at hff; exact hff
  nlinarith

end FixedClass.Fourier
