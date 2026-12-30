/-
Orthogonal projection away from part of a moving frame.
-/
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {ι : Type} [DecidableEq ι]

namespace MovingFrame

def subtract (G : Form E) (v : ι → E) (s : Finset ι) (w : E) :=
  w - ∑ j ∈ s, G (v j) w • v j

omit [FiniteDimensional ℝ E]

theorem orthogonal {G : Form E} {v : ι → E} {s : Finset ι} (w : E)
    (h : ∀ i ∈ s, ∀ j ∈ s, G (v i) (v j) = if i = j then 1 else 0) {i : ι} (hi : i ∈ s) :
    G (v i) (subtract G v s w) = 0 := by
  simp only [subtract,map_sub,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [h i hi i hi]
  intro j hj he
  rw [h i hi j hj,if_neg (Ne.symm he),mul_zero]

theorem start {b : ι → E} {s : Finset ι} (i : ι) (hi : i ∉ s)
    (h : ∀ j k, g x (b j) (b k) = if j = k then 1 else 0) :
    subtract (g x) b s (b i) = b i := by
  unfold subtract
  rw [Finset.sum_eq_zero,sub_zero]
  intro j hj
  rw [h j i,if_neg (show j ≠ i by rintro rfl;contradiction),zero_smul]

omit [DecidableEq ι] in
theorem regular {v : ι → E → E} {s : Finset ι} (w : E)
    (hs : ∀ i ∈ s, ContDiffAt ℝ ∞ (v i) x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => subtract (g y) (fun j => v j y) s w) x := by
  apply contDiffAt_const.sub
  apply ContDiffAt.sum
  intro j hj
  exact ((hg.clm_apply (hs j hj)).clm_apply contDiffAt_const).smul (hs j hj)
end MovingFrame
end
end PolarHeat.Geometry
