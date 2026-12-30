/-
Short continuation along rays places the entire locally Euclidean image in one exponential flat.
-/
import PolarHeat.EuclideanExtension
import PolarHeat.GeodesicSteps


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

theorem whole (hf : FlatMap f) {F : Submodule ℝ T}
    (hi : ∀ u ∈ ball 0 r, lift d f u ∈ F) :
    range f ⊆ range (q.chart F) := by
  rintro _ ⟨u,rfl⟩
  have hc : Continuous (fun s : ℝ => s • u) := by fun_prop
  have hh : ∀ᶠ s : ℝ in 𝓝 0, s • u ∈ ball (0:W) r :=
    hc.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using p.pos))
  obtain ⟨s,hs,hp⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  let w := s⁻¹ • lift d f (s • u)
  have he : ‖w‖ = ‖u‖ := by
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      (p.lifted hp).2,norm_smul,Real.norm_of_nonneg hs.le,inv_mul_cancel_left₀ hs.ne']
  refine ⟨⟨w,F.smul_mem _ (hi _ hp)⟩,?_⟩
  have h₁ := q.ray w
  rw [he] at h₁
  have h₂ := (hf.ray u).continue h₁ q.sym (by simp [p.base,q.zero]) (by
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    have hl := p.segment hp (t := t/s)
      ⟨(div_pos ht.1 hs).le,(div_le_one hs).mpr ht.2.le⟩
    rw [smul_smul,div_mul_cancel₀ _ hs.ne'] at hl
    simp only [w,smul_smul,← div_eq_mul_inv,hl])
  simpa [chart] using h₂.symm
end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
