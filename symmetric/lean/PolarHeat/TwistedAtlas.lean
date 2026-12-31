/-
The moving exponential charts have smooth transitions.
-/
import PolarHeat.TwistedPatch
import PolarHeat.RotationNorms

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

def slide (r : Twist S) (g : SO ι) (A : Mat ι) := g.val * A * ((r.σ g)⁻¹).val

lemma slide_smooth (r : Twist S) (g : SO ι) : ContDiff ℝ ∞ (r.slide g) :=
  (contDiff_const.mul contDiff_id).mul contDiff_const

lemma raw_act (x : r.Space) (g : SO ι) : raw (act g x) = r.slide g (raw x) := rfl

lemma slide_inner (r : Twist S) (g : SO ι) (A B : Mat ι) :
    ⟪r.slide g A,r.slide g B⟫ = ⟪A,B⟫ := by rw [slide,slide,mul_right_dot,mul_left_dot]

namespace PatchData
variable (d : PatchData r)

abbrev charts (d : PatchData r) : ChartedSpace S r.Space where
  atlas := Set.range d.patch
  chartAt := d.patch
  mem_chart_source := d.base
  chart_mem_atlas x := ⟨x,rfl⟩

omit d in
lemma ambient (x : r.Space) :
    ContDiff ℝ ∞ (fun v : S => r.slide (choose x) (exp v.val)) :=
  (r.slide_smooth _).comp (MatrixFlow.smooth.comp S.subtypeL.contDiff)

lemma transition (x y : r.Space) (v : S) (hv : act (choose x) (travel r v) ∈ (d.patch y).source) :
    ContDiffAt ℝ ∞ (d.patch y ∘ (d.patch x).symm) v := by
  have hm : act (choose y)⁻¹ (act (choose x) (travel r v)) ∈ d.U := hv.2.1
  change ContDiffAt ℝ ∞ (d.L ∘ r.slide (choose y)⁻¹ ∘
    (fun w : S => r.slide (choose x) (exp w.val))) v
  exact (d.smooth _ hm).comp v (((r.slide_smooth (choose y)⁻¹).comp (ambient x)).contDiffAt)

theorem manifold : letI := d.charts
    IsManifold 𝓘(ℝ,S) ∞ r.Space := by
  letI := d.charts
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ v hv
  exact (d.transition x y v hv.1.2).contDiffWithinAt

end PatchData

end Twist

end
end PolarHeat.RotationGroup
