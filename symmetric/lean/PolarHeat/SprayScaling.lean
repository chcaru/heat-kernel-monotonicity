/-
Scaling a geodesic velocity and slowing its time by the same factor preserves the spray equation.
-/
import PolarHeat.SprayLine


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

def slow (r : ℝ) : (E × E) →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E E).prod (r • ContinuousLinearMap.snd ℝ E E)

omit [FiniteDimensional ℝ E]

theorem shorter {r : ℝ} (hr : r ∈ I) (v : E × E) :
    dist (slow r v) (x,0) ≤ dist v (x,0) := by
  change dist (v.1, r • v.2) (x,0) ≤ _
  simp only [Prod.dist_eq,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hr.1]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hr.2)

lemma shorten {P : E × E → Prop} (h : ∀ᶠ q in 𝓝 (x,(0:E)), P q) :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ r ∈ I, P (slow r q) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds _ hδ] with q hq r hr
  exact hh ((shorter hr q).trans_lt hq)

theorem scale_spray (g : E → Form E) (v : E × E) (r : ℝ) :
    slow r (r • spray g v) = spray g (slow r v) := by
  change (r • v.2, r • r • acceleration g v) =
    (r • v.2, acceleration g (v.1,r • v.2))
  have he : correction g (v.1,r • v.2) = r • r • correction g v := by
    ext u
    simp only [correction,force,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.flip_apply,
      map_smul,smul_eq_mul]
    ring
  rw [acceleration,acceleration,he,map_smul,map_smul]
end GeodesicFamily
end
end PolarHeat.Geometry
