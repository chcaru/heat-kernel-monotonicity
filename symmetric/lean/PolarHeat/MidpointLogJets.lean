/-
Limits for the logarithmic derivatives of each regular midpoint branch, including the full first correction.
-/
import PolarHeat.PhaseHessian
import PolarHeat.DriftCorrection
import PolarHeat.TwoLifts

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable {z u v : V} (a : InteriorAt R (mid z) G)
    (hs : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (G t))
    (hp : ∀ t : ℝ, 0 < t → ∀ x, 0 < G t x)
    (hc : CentralValues R z)

include a hp in
lemma log_two (u v : V) :
    Tendsto (fun t => second (log ∘ G t) (mid z) u v + ⟪u,v⟫/(2*t))
      (𝓝[>] (0:ℝ)) (𝓝 (second (logAmp R) (mid z) u v)) := by
  refine ((a.log_limit u v).comp (atStart_fix _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (a.log_spatial ht (hp t ht) _ _).symm

include a hs hp hc in
lemma log_one (v : V) :
    Tendsto (fun t => (fderiv ℝ (log ∘ G t) (mid z) v + ⟪v,z⟫/(4*t) -
      ⟪curvature R z,v⟫)/t) (𝓝[>] (0:ℝ)) (𝓝 (D v (correction R G) (mid z))) := by
  have hx : Star R (mid z) := by
    intro i
    rw [mid,real_inner_smul_right]
    rcases hc i with h|h|h <;> rw [h] <;> norm_num
  have hh := a.drift_correction hx (fun _ ht => (hs _ ht).differentiable (by decide)) hp v
  refine (hh.comp (atStart_fix _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Spatial.log_gradient (hs _ ht).contDiffAt (hp _ ht _)]
  simp only [Function.comp_apply,Face.drift,D,mid,half_amp R z hc,real_inner_smul_right]
  ring

end InteriorAt
end
end PolarHeat.Riemann
