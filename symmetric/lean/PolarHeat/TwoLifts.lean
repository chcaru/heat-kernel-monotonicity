/-
The second derivative of two equidistant off-cut branches.
An arbitrary remainder, small only in the scaled mixed derivative,
is allowed.
-/
import PolarHeat.OffCut

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {K : ℝ → V → ℝ}
    {S : ℝ → ℝ} {x v c z : V}

namespace PDE

omit [FiniteDimensional ℝ V] in
lemma amp_even (R : ι → Factor V) (x : V) : amp R (-x) = amp R x := by
  simp only [amp,logAmp,logFactor,inner_neg_right,mul_neg,sinc_neg]

end PDE

omit [FiniteDimensional ℝ V] in
lemma second_add {f g : V → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : V) :
    second (fun y => f y + g y) x v w = second f x v w + second g x v w := by
  have he := fixed_second (hf.add hg) x v w
  refine he.unique (((fixed_second hf x v w).add (fixed_second hg x v w)).congr_of_eventuallyEq ?_)
  apply Eventually.of_forall
  intro t
  have hd := ((hf.differentiable (by norm_num) (x + t • v)).hasFDerivAt.add
    (hg.differentiable (by norm_num) _).hasFDerivAt).fderiv
  exact congrArg (fun D : StrongDual ℝ V => D w) hd

def mid (z : V) : V := (1/2 : ℝ) • z

def CentralValues (R : ι → Factor V) (z : V) : Prop :=
  ∀ i, ⟪(R i).a,z⟫ = 0 ∨ ⟪(R i).a,z⟫ = 1 ∨ ⟪(R i).a,z⟫ = -1

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma CentralValues.neg (h : CentralValues R z) : CentralValues R (-z) := by
  intro i
  rw [inner_neg_right]
  rcases h i with e|e|e <;> simp [e]

theorem OffCut.midpoint (h : OffCut R S K 0 (mid z))
    (hr : CentralValues R z) (hv : ⟪v,z⟫ = 0) :
    Tendsto (fun t => 2*t * (S t * second (K t) (mid z) v z)) (𝓝[>] 0)
      (𝓝 (-(1/2 * ‖z‖ ^ 2) * (amp R (mid z) * ⟪curvature R z,v⟫))) := by
  have hp : ⟪mid z - 0,v⟫ = 0 := by simp [mid, real_inner_smul_left, real_inner_comm v z, hv]
  simpa only [sub_zero, mid, real_inner_smul_left, real_inner_self_eq_norm_sq, half_amp R z hr]
    using h.mixed hp hv

theorem OffCut.opposite (h : OffCut R S K z (mid z))
    (hr : CentralValues R z) (hv : ⟪v,z⟫ = 0) :
    Tendsto (fun t => 2*t * (S t * second (K t) (mid z) v z)) (𝓝[>] 0)
      (𝓝 (-(1/2 * ‖z‖ ^ 2) * (amp R (mid z) * ⟪curvature R z,v⟫))) := by
  have he : mid z - z = mid (-z) := by unfold mid; module
  have hp : ⟪mid z - z,v⟫ = 0 := by
    rw [he,mid,real_inner_smul_left,inner_neg_left,real_inner_comm v z,hv,neg_zero,mul_zero]
  have hh := h.mixed hp hv
  have hκ : curvature R (-z) = -curvature R z := by
    simp only [curvature, inner_neg_right, mul_neg, neg_smul, sum_neg_distrib]
  rw [he,show mid (-z) = (1/2 : ℝ) • (-z) from rfl,half_amp R (-z) hr.neg v,hκ,real_inner_smul_left,inner_neg_left,
    real_inner_self_eq_norm_sq,inner_neg_left,smul_neg,amp_even] at hh
  simpa [mid] using hh
end
end PolarHeat
