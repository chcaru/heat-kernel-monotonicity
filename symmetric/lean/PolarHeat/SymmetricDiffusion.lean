/-
Positive square roots of a symmetric semigroup on an arbitrary real Hilbert space.
-/
import PolarHeat.StableEigenspaces
import PolarHeat.Rigidity

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A symmetric operator semigroup on the positive half-line. Only
time one needs a compactness check and an upper spectral bound. -/
structure Diffusion (T : ℝ → H →L[ℝ] H) : Prop where
  compact : IsCompactOperator (T 1)
  symm : ∀ t, 0 < t → ∀ x y, ⟪T t x,y⟫ = ⟪x,T t y⟫
  add : ∀ t, 0 < t → ∀ s, 0 < s → ∀ x, T (t+s) x = T t (T s x)
  strong : ∀ x, ContinuousOn (fun t => T t x) (Set.Ioi 0)
  upper : ∀ (a : ℝ) x, x ≠ 0 → T 1 x = a • x → a ≤ 1

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

omit [CompleteSpace H] in
theorem positive (ht : 0 < t) (x : H) : 0 ≤ ⟪x,T t x⟫ := by
  have h := half_pos ht
  rw [← add_halves t,d.add _ h _ h,← d.symm _ h,real_inner_self_eq_norm_sq]
  positivity

omit [CompleteSpace H] in
theorem halve (ht : 0 < t) (ha : 0 < a) (he : T (t+t) x = (a*a) • x) :
    T t x = a • x := by
  let y := T t x - a • x
  have hy : T t y = -(a • y) := by
    unfold y
    rw [map_sub,map_smul,← d.add _ ht _ ht,he,smul_sub,smul_smul,neg_sub]
  have hp := d.positive ht y
  rw [hy,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  by_contra hn
  have h := mul_pos ha (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  exact h.not_ge (neg_nonneg.mp hp)
end Diffusion
end
end PolarHeat
