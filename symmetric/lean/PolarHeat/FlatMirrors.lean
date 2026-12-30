/-
Euclidean point reflections satisfy the same global midpoint and local symmetry laws.
-/
import PolarHeat.PointReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace PointReflections

def euclidean (x : V) : V ≃ᵢ V := IsometryEquiv.constVSub (V:=V) (x+x)

omit [InnerProductSpace ℝ V] in
@[simp] lemma euclidean_apply (x y : V) : euclidean x y = x+x-y := rfl

theorem middle {γ : ℝ → V} (hg : Segment γ) :
    euclidean (γ (1/2)) (γ 0) = γ 1 := by
  have hu : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have ha := hg 0 (by simp) (1/2) hu
  have hb := hg 1 (by simp) (1/2) hu
  norm_num [dist_eq_norm] at ha hb
  have h := parallelogram_law_with_norm ℝ (γ 0 - γ (1/2)) (γ 1 - γ (1/2))
  rw [sub_sub_sub_cancel_right,ha,hb] at h
  have he : γ 0 - γ (1/2) + (γ 1 - γ (1/2)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [euclidean_apply]
  exact sub_eq_zero.mp (by rw [show γ (1/2) + γ (1/2) - γ 0 - γ 1 =
      -(γ 0 - γ (1/2) + (γ 1 - γ (1/2))) by abel,he,neg_zero])

theorem flat : PointReflections (euclidean (V:=V)) := by
  refine ⟨fun x => by simp,fun x y => by simp,fun y => ?_,⟨1,one_pos,?_⟩,middle⟩
  · simp only [euclidean_apply]
    fun_prop
  intro x y _
  rw [euclidean_apply,dist_eq_norm,show y - (x+x-y) = (2:ℝ) • (y-x) by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg two_pos.le,dist_comm x y,dist_eq_norm]

end PointReflections
end
end PolarHeat.Riemann
