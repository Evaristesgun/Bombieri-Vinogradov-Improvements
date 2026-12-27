import Mathlib

/-!
# The integer computation in Appendix A

W. Zhou, Hexagon 2612.09480v1, Appendix A.  With `t₁ = 6`, `P₁ = 8192`, `ρ₆ = P₁`,
`ρ_{k-1} = 3ρ_k + 3`, `D₀ = 0` and, for `1 ≤ k ≤ 6`,
```
S_k = k(k+1)/2,  n_k = k(S_k + 2),  J_k = S_k (2k-1)²,
G_k = ∏_{l=k}^{n_k - 1} (2 + binom(l, k-1)),
L_k = 1 + 2^{k-1} G_k (6ρ_k + 3D_{k-1} + 8),  D_k = 2 + k J_k L_k,
```
the paper states that the integers `100 k (S_k + 1)(k + J_k) L_k` have bit lengths
`36, 67, 205, 680, 1968, 4890`, that `D₆` has bit length `4879`, and hence
`A₁ = max(…, 3D₆ + 2P₁ + 5) < 2^{4890}`.

All of these are checked here by the Lean kernel (`decide +kernel`, exact integer
arithmetic).  A bit length `b` of `N` is expressed as `2^{b-1} ≤ N < 2^b`.

The definitions of `S, n, J, G, L, D` transcribe the paper; the only change for computation
is that binomial coefficients are evaluated through `descFactorial`, which is proved equal to
`Nat.choose` (`G_eq_G'`).
-/

namespace FixedClass.AppendixA

def P₁ : ℕ := 8192

/-- `ρ_k = 8192 · 3^{6-k} + (3^{7-k} - 3)/2`, the solution of `ρ₆ = P₁`,
`ρ_{k-1} = 3ρ_k + 3` (`rho_rec`). -/
def rho (k : ℕ) : ℕ := P₁ * 3 ^ (6 - k) + (3 ^ (7 - k) - 3) / 2

theorem rho_six : rho 6 = P₁ := by decide

theorem rho_rec : ∀ k ∈ Finset.Icc 1 6, rho (k - 1) = 3 * rho k + 3 := by decide

def S (k : ℕ) : ℕ := k * (k + 1) / 2
def n (k : ℕ) : ℕ := k * (S k + 2)
def J (k : ℕ) : ℕ := S k * (2 * k - 1) ^ 2

/-- `G_k = ∏_{l=k}^{n_k-1} (2 + binom(l, k-1))`, as in the paper. -/
def G (k : ℕ) : ℕ := ∏ l ∈ Finset.Ico k (n k), (2 + Nat.choose l (k - 1))

/-- The same product with `binom(l, j) = l(l-1)⋯(l-j+1)/j!`, fast to evaluate. -/
def G' (k : ℕ) : ℕ := ∏ l ∈ Finset.Ico k (n k), (2 + l.descFactorial (k - 1) / (k - 1).factorial)

theorem G_eq_G' (k : ℕ) : G k = G' k := by
  unfold G G'
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Nat.choose_eq_descFactorial_div_factorial]

/-- `D₀ = 0`, `D_k = 2 + k J_k L_k` with `L_k = 1 + 2^{k-1} G_k (6ρ_k + 3D_{k-1} + 8)`. -/
def D : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 + (k + 1) * J (k + 1) * (1 + 2 ^ k * G (k + 1) * (6 * rho (k + 1) + 3 * D k + 8))

/-- `L_k = 1 + 2^{k-1} G_k (6ρ_k + 3D_{k-1} + 8)`. -/
def L (k : ℕ) : ℕ := 1 + 2 ^ (k - 1) * G k * (6 * rho k + 3 * D (k - 1) + 8)

theorem D_succ (k : ℕ) : D (k + 1) = 2 + (k + 1) * J (k + 1) * L (k + 1) := by
  simp [D, L]

/-- `100 k (S_k + 1)(k + J_k) L_k`. -/
def V (k : ℕ) : ℕ := 100 * k * (S k + 1) * (k + J k) * L k

/-- The same definitions with `G'` in place of `G`, used only for evaluation. -/
def D' : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 + (k + 1) * J (k + 1) * (1 + 2 ^ k * G' (k + 1) * (6 * rho (k + 1) + 3 * D' k + 8))

def L' (k : ℕ) : ℕ := 1 + 2 ^ (k - 1) * G' k * (6 * rho k + 3 * D' (k - 1) + 8)

def V' (k : ℕ) : ℕ := 100 * k * (S k + 1) * (k + J k) * L' k

theorem D_eq_D' (k : ℕ) : D k = D' k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [D, D', ih, G_eq_G']

theorem V_eq_V' (k : ℕ) : V k = V' k := by
  simp [V, V', L, L', D_eq_D', G_eq_G']

/-! ## The values -/

theorem small_values :
    (S 1, S 2, S 3, S 4, S 5, S 6) = (1, 3, 6, 10, 15, 21) ∧
    (n 1, n 2, n 3, n 4, n 5, n 6) = (3, 10, 24, 48, 85, 138) ∧
    (J 1, J 2, J 3, J 4, J 5, J 6) = (1, 27, 150, 490, 1215, 2541) := by
  decide

/-- Bit length `36`. -/
theorem V1_bits : 2 ^ 35 ≤ V 1 ∧ V 1 < 2 ^ 36 := by
  rw [V_eq_V']; decide +kernel

/-- Bit length `67`. -/
theorem V2_bits : 2 ^ 66 ≤ V 2 ∧ V 2 < 2 ^ 67 := by
  rw [V_eq_V']; decide +kernel

/-- Bit length `205`. -/
theorem V3_bits : 2 ^ 204 ≤ V 3 ∧ V 3 < 2 ^ 205 := by
  rw [V_eq_V']; decide +kernel

/-- Bit length `680`. -/
theorem V4_bits : 2 ^ 679 ≤ V 4 ∧ V 4 < 2 ^ 680 := by
  rw [V_eq_V']; decide +kernel

/-- Bit length `1968`. -/
theorem V5_bits : 2 ^ 1967 ≤ V 5 ∧ V 5 < 2 ^ 1968 := by
  rw [V_eq_V']; decide +kernel

/-- Bit length `4890`. -/
theorem V6_bits : 2 ^ 4889 ≤ V 6 ∧ V 6 < 2 ^ 4890 := by
  rw [V_eq_V']; decide +kernel

/-- `D₆` has bit length `4879`. -/
theorem D6_bits : 2 ^ 4878 ≤ D 6 ∧ D 6 < 2 ^ 4879 := by
  rw [D_eq_D']; decide +kernel

/-- `A₁ = max(V₁, …, V₆, 3D₆ + 2P₁ + 5)`. -/
def A₁ : ℕ := max (max (max (V 1) (V 2)) (max (V 3) (V 4))) (max (max (V 5) (V 6)) (3 * D 6 + 2 * P₁ + 5))

/-- **`A₁ < 2^{4890}`**, as claimed in Appendix A. -/
theorem A₁_lt : A₁ < 2 ^ 4890 := by
  have h1 := V1_bits.2; have h2 := V2_bits.2; have h3 := V3_bits.2; have h4 := V4_bits.2
  have h5 := V5_bits.2; have h6 := V6_bits.2; have hD := D6_bits.2
  have hD' : 3 * D 6 + 2 * P₁ + 5 < 2 ^ 4890 := by
    have : 3 * 2 ^ 4879 + 2 * P₁ + 5 ≤ 2 ^ 4890 := by unfold P₁; decide +kernel
    omega
  have e1 : (2 : ℕ) ^ 36 ≤ 2 ^ 4890 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e2 : (2 : ℕ) ^ 67 ≤ 2 ^ 4890 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e3 : (2 : ℕ) ^ 205 ≤ 2 ^ 4890 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e4 : (2 : ℕ) ^ 680 ≤ 2 ^ 4890 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e5 : (2 : ℕ) ^ 1968 ≤ 2 ^ 4890 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  unfold A₁
  simp only [max_lt_iff]
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, h6⟩, hD'⟩⟩

end FixedClass.AppendixA
