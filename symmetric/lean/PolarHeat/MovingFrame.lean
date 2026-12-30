/-
Smooth isometries from a fixed Euclidean space to each metric in a neighborhood.
-/
import PolarHeat.LocalOrthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {ι : Type} [DecidableEq ι]

namespace MovingFrame

variable [Fintype ι]

def matrix (e : OrthonormalBasis ι ℝ E) (v : ι → E) :=
  ∑ i, (innerSL ℝ (e i)).smulRight (v i)

omit [FiniteDimensional ℝ E] in
lemma column (e : OrthonormalBasis ι ℝ E) (v : ι → E) (i : ι) : matrix e v (e i) = v i := by
  rw [matrix,_root_.sum_apply]
  simp [innerSL_apply_apply,e.inner_eq_ite,ite_smul]

omit [FiniteDimensional ℝ E] in
theorem frame (e : OrthonormalBasis ι ℝ E) {b : ι → E}
    (hb : ∀ i j, g x (b i) (b j) = if i = j then 1 else 0)
    (hg : ∀ᶠ y in 𝓝 x, Regular g y) :
    ∃ A : E → E →L[ℝ] E, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y ∧
      ∀ u w, g y (A y u) (A y w) = ⟪u,w⟫ := by
  obtain ⟨v,_,hv⟩ := partial_frame hb hg Finset.univ
  refine ⟨fun y => matrix e (fun i => v i y),?_⟩
  filter_upwards [hv] with y hy
  constructor
  · apply ContDiffAt.sum
    intro j hj
    exact ((ContinuousLinearMap.smulRightL ℝ E E) (innerSL ℝ (e j))).contDiff.comp_contDiffAt y
      (hy.1 _ hj)
  intro u w
  rw [← e.sum_repr u,← e.sum_repr w]
  simp only [map_sum,map_smul,column,_root_.sum_apply,_root_.smul_apply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,smul_eq_mul,
    hy.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _),e.inner_eq_ite,Finset.mul_sum]
end MovingFrame
end
end PolarHeat.Geometry
