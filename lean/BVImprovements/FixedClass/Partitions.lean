import Mathlib

/-!
# The case analysis of Section 11

W. Zhou, Hexagon 2612.09480v1, Section 11.3 ("Noncentral partitions") and 11.4.

After the combinatorial decomposition a term is a product of `j` coordinates with base-`x`
logarithms `t₁ ≥ ⋯ ≥ t_j`, each `> 0.16`, whose sum lies in `[1, 1 + log_x 2]`.  The paper
claims that every such term is handled by one of

* Section 11.2 (one or two coordinates, or three with largest `t₁ ≤ 0.41`);
* test (i)  (Maynard, Lemma 8.6), test (ii) (Lemma 8.5), test (iii) (Proposition 8.3);
* a central box (Section 11.4): both sides of a split between `1/2 - δ` and `1/2 + δ`, each
  with at least two coordinates.

This file proves that the case analysis has no gaps, with an explicit slack `κ ≤ 10⁻⁶` for
the `o(1)` terms (dyadic scales, `log_x 2`), for every `0 < θ < δ < 1/96 000 000` and every
`ϑ = log_x Q ≤ 1/2 + θ + κ`.  It also checks the numerical side conditions quoted from
Maynard and from Fouvry–Radziwiłł, and that `j ≥ 7` coordinates cannot occur.

The external results themselves (Maynard's Lemmas 8.5, 8.6, Proposition 8.3) are not
formalized; only the claim that their numerical hypotheses hold in every case is.
-/

namespace FixedClass.Partitions

/-- The parameters: `θ < δ < λ/48 = 1/96 000 000`, slack `κ`, and `ϑ = log_x Q`. -/
structure Params where
  θ : ℝ
  δ : ℝ
  κ : ℝ
  ϑ : ℝ
  hθ : 0 < θ
  hθδ : θ < δ
  hδ : δ < 1 / 96000000
  hκ0 : 0 ≤ κ
  hκ : κ ≤ 1 / 1000000
  hϑ : ϑ ≤ 1 / 2 + θ + κ

variable (π : Params)

/-- Test (i): the side `s'` exceeds `1/2 + δ`, is at most `0.565`, and its smaller block `l`
satisfies `s'/4 < l ≤ s'/2` (so `L' ≤ K ≤ (K L')^{3/4}` after ordering). -/
def TestI (s' l : ℝ) : Prop :=
  1 / 2 + π.δ < s' ∧ s' ≤ 0.565 ∧ s' / 4 < l ∧ l ≤ s' - l

/-- Test (ii) with blocks `k` and `l` (`L'` a single coordinate). -/
def TestII (k l : ℝ) : Prop :=
  1 / 2 + π.δ < k + l ∧ 3 * k - l + π.ϑ < 0.99 ∧ k - l + 2 * π.ϑ < 0.99

/-- Test (iii) with blocks `k` and `l`. -/
def TestIII (k l : ℝ) : Prop :=
  1 / 2 + π.δ < k + l ∧ k + π.ϑ < 0.97 ∧ (k + l) + π.ϑ / 7 < 0.68 ∧ (k + l) + 3 * l + π.ϑ < 1.77

/-- A central box: both sides between `1/2 - δ` and `1/2 + δ`. -/
def Central (S₁ S₂ : ℝ) : Prop :=
  1 / 2 - π.δ ≤ S₁ ∧ S₁ ≤ 1 / 2 + π.δ ∧ 1 / 2 - π.δ ≤ S₂ ∧ S₂ ≤ 1 / 2 + π.δ

/-- The sizes of the coordinates: each exceeds `0.16`, the sum is in `[1, 1 + κ]`. -/
def Sizes (κ : ℝ) {j : ℕ} (t : Fin j → ℝ) : Prop :=
  (∀ i, 0.16 < t i) ∧ 1 ≤ ∑ i, t i ∧ ∑ i, t i ≤ 1 + κ

/-! ## Coverage -/

/-- **Seven or more coordinates do not occur**: `7 · 0.16 > 1 + κ`.  (This is `z⁷ > 2x`.) -/
theorem no_seven {j : ℕ} (hj : 7 ≤ j) (t : Fin j → ℝ) (ht : Sizes π.κ t) : False := by
  obtain ⟨hpos, -, hsum⟩ := ht
  have hκ := π.hκ
  have h7 : ∑ i : Fin j, (0.16 : ℝ) ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => (hpos i).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  have : (7 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

/-- **Three coordinates**: either `t₁ ≤ 0.41` (Section 11.2) or test (ii) with
`(k, l) = (t₃, t₁)`. -/
theorem cover_three {t₁ t₂ t₃ : ℝ} (h12 : t₂ ≤ t₁) (h23 : t₃ ≤ t₂) (h3 : 0.16 < t₃)
    (hs : 1 ≤ t₁ + t₂ + t₃) (hs' : t₁ + t₂ + t₃ ≤ 1 + π.κ) :
    t₁ ≤ 0.41 ∨ TestII π t₃ t₁ := by
  have := π.hθ; have := π.hθδ; have := π.hδ; have := π.hκ0; have := π.hκ; have := π.hϑ
  by_cases h : t₁ ≤ 0.41
  · exact Or.inl h
  · push Not at h
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Four coordinates**, split `(1,4) | (2,3)`: a central box, test (i) on either side, or
test (ii) with `(k, l) = (t₄, t₁)`. -/
theorem cover_four {t₁ t₂ t₃ t₄ : ℝ} (h12 : t₂ ≤ t₁) (h23 : t₃ ≤ t₂) (h34 : t₄ ≤ t₃)
    (h4 : 0.16 < t₄) (hs : 1 ≤ t₁ + t₂ + t₃ + t₄) (hs' : t₁ + t₂ + t₃ + t₄ ≤ 1 + π.κ) :
    Central π (t₁ + t₄) (t₂ + t₃) ∨ TestI π (t₁ + t₄) t₄ ∨ TestI π (t₂ + t₃) t₃ ∨
      TestII π t₄ t₁ := by
  have := π.hθ; have := π.hθδ; have := π.hδ; have := π.hκ0; have := π.hκ; have := π.hϑ
  by_cases hA : t₁ + t₄ ≤ 1 / 2 + π.δ
  · by_cases hB : t₂ + t₃ ≤ 1 / 2 + π.δ
    · left; refine ⟨?_, hA, ?_, hB⟩ <;> linarith
    · -- the side `(2,3)` is at most `0.56 + κ` < `0.565`
      push Not at hB
      right; right; left
      refine ⟨hB, ?_, ?_, ?_⟩ <;> linarith
  · push Not at hA
    by_cases hC : t₁ + t₄ ≤ 0.565
    · right; left
      refine ⟨hA, hC, ?_, ?_⟩ <;> linarith
    · push Not at hC
      right; right; right
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- In the four-coordinate case `t₂ + t₃ ≤ 0.56 + κ`, as claimed. -/
theorem four_middle_le {t₁ t₂ t₃ t₄ : ℝ} (h12 : t₂ ≤ t₁) (h23 : t₃ ≤ t₂) (h4 : 0.16 < t₄)
    (hs' : t₁ + t₂ + t₃ + t₄ ≤ 1 + π.κ) : t₂ + t₃ ≤ 0.56 + π.κ := by
  have := π.hκ0; linarith

/-- **Five coordinates**, split `(1,2) | (3,4,5)`: a central box, test (i) on the first side,
or test (iii) with `k = t₃ + t₄`, `l = t₅`. -/
theorem cover_five {t₁ t₂ t₃ t₄ t₅ : ℝ} (h12 : t₂ ≤ t₁) (h23 : t₃ ≤ t₂) (h34 : t₄ ≤ t₃)
    (h45 : t₅ ≤ t₄) (h5 : 0.16 < t₅) (hs : 1 ≤ t₁ + t₂ + t₃ + t₄ + t₅)
    (hs' : t₁ + t₂ + t₃ + t₄ + t₅ ≤ 1 + π.κ) :
    Central π (t₁ + t₂) (t₃ + t₄ + t₅) ∨ TestI π (t₁ + t₂) t₂ ∨ TestIII π (t₃ + t₄) t₅ := by
  have := π.hθ; have := π.hθδ; have := π.hδ; have := π.hκ0; have := π.hκ; have := π.hϑ
  by_cases hA : t₁ + t₂ ≤ 1 / 2 + π.δ
  · by_cases hB : t₃ + t₄ + t₅ ≤ 1 / 2 + π.δ
    · left; refine ⟨?_, hA, ?_, hB⟩ <;> linarith
    · push Not at hB
      right; right
      refine ⟨by linarith, ?_, ?_, ?_⟩ <;> linarith
  · push Not at hA
    right; left
    refine ⟨hA, ?_, ?_, ?_⟩ <;> linarith

/-- **Six coordinates**, split `(1,2,3) | (4,5,6)`: a central box or test (i) on the first side,
grouping `t₁ t₂` against `t₃`. -/
theorem cover_six {t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} (h12 : t₂ ≤ t₁) (h23 : t₃ ≤ t₂) (h34 : t₄ ≤ t₃)
    (h45 : t₅ ≤ t₄) (h56 : t₆ ≤ t₅) (h6 : 0.16 < t₆) (hs : 1 ≤ t₁ + t₂ + t₃ + t₄ + t₅ + t₆)
    (hs' : t₁ + t₂ + t₃ + t₄ + t₅ + t₆ ≤ 1 + π.κ) :
    Central π (t₁ + t₂ + t₃) (t₄ + t₅ + t₆) ∨ TestI π (t₁ + t₂ + t₃) t₃ := by
  have := π.hθ; have := π.hθδ; have := π.hδ; have := π.hκ0; have := π.hκ; have := π.hϑ
  by_cases hA : t₁ + t₂ + t₃ ≤ 1 / 2 + π.δ
  · left; refine ⟨?_, hA, ?_, ?_⟩ <;> linarith
  · push Not at hA
    right
    refine ⟨hA, ?_, ?_, ?_⟩ <;> linarith

/-! ## The numerical side conditions of the external results -/

/-- **Test (i)**: Maynard's Lemma 8.6 needs `s' < 4/7 - ε` and
`1/2 - ε/2 < ϑ < 127/224 - 10 ε`; both hold with `ε = 10⁻⁵`. -/
theorem testI_side (hϑ' : 1 / 2 - π.κ ≤ π.ϑ) :
    (0.565 : ℝ) < 4 / 7 - 1 / 100000 ∧ 1 / 2 - (1 / 100000) / 2 < π.ϑ ∧
      π.ϑ < 127 / 224 - 10 * (1 / 100000) := by
  have := π.hθ; have := π.hθδ; have := π.hδ; have := π.hκ0; have := π.hκ; have := π.hϑ
  refine ⟨by norm_num, by linarith, by linarith⟩

/-- **Test (ii)**: `3k - l + ϑ < 0.99` and `k - l + 2ϑ < 0.99` give
`K³ Q < L' x^{1-ε}` and `K Q² < L' x^{1-ε}` for `ε < 0.01`. -/
theorem testII_side {k l : ℝ} (h1 : 3 * k - l + π.ϑ < 0.99) (h2 : k - l + 2 * π.ϑ < 0.99) :
    3 * k + π.ϑ < l + (1 - 1 / 100) ∧ k + 2 * π.ϑ < l + (1 - 1 / 100) := by
  constructor <;> linarith

/-- **Test (iii)**: Maynard's Proposition 8.3 needs `0.68 < 153/224 - 10ε`,
`1.77 < 57/32 - 10ε` and `Q < x^{7/10 - ε}`. -/
theorem testIII_side :
    (0.68 : ℝ) < 153 / 224 - 10 * (1 / 10000) ∧ (1.77 : ℝ) < 57 / 32 - 10 * (1 / 10000) ∧
      π.ϑ < 7 / 10 - 1 / 10000 := by
  have := π.hθ; have := π.hδ; have := π.hθδ; have := π.hκ; have := π.hϑ
  refine ⟨by norm_num, by norm_num, by linarith⟩

/-- **Fouvry–Radziwiłł, Corollary 1.1(iii)**, size tests with `ε = 10⁻⁴`:
`0.16 < 101/630 - ε` and `1/2 + θ < 53/105 - ε`. -/
theorem fouvryRadziwill_side :
    (0.16 : ℝ) < 101 / 630 - 1 / 10000 ∧ 1 / 2 + π.θ < 53 / 105 - 1 / 10000 := by
  have := π.hθδ; have := π.hδ
  constructor <;> [norm_num; linarith]

/-- **Central boxes**: `(1/2 + δ) · 0.3 < 0.16`, so both factors of the longer side have size at
least `M^{0.3}`; and `2θ < 2δ < λ/24`, so the length conditions (9.2) of Section 9 hold. -/
theorem central_side :
    (1 / 2 + π.δ) * 0.3 < 0.16 ∧ 2 * π.θ < (1 / 2000000) / 24 ∧ 2 * π.δ < (1 / 2000000) / 24 := by
  have := π.hθ; have := π.hθδ; have := π.hδ
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- In a central box the longer side `M` satisfies `x^{1/2} ≤ M ≤ x^{1/2+δ}` up to `κ`. -/
theorem central_longer {S₁ S₂ : ℝ} (h : Central π S₁ S₂) (hle : S₂ ≤ S₁)
    (hs : 1 ≤ S₁ + S₂) : 1 / 2 ≤ S₁ ∧ S₁ ≤ 1 / 2 + π.δ := by
  obtain ⟨-, h2, -, -⟩ := h
  constructor <;> linarith

end FixedClass.Partitions
