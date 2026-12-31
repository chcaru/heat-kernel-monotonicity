/-
Run the two horizontal and vertical geodesics in parallel in the given product.
-/
import PolarHeat.SmallRectangles
import PolarHeat.GeodesicDetermination

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ} [FiniteDimensional ℝ T]

theorem mixed_geodesic (hv : v ∈ p.directions d) (hw : w ∈ (p.directions d)ᗮ) :
    Riemann.Geodesic ‖v+w‖ (fun t : ℝ =>
      p.e.symm ((p.e (q.exp (t • v))).1,(p.e (q.exp (t • w))).2)) := by
  intro t
  obtain ⟨r,hr,ha⟩ := q.ray v t
  obtain ⟨s,hs,hb⟩ := q.ray w t
  refine ⟨min r s,lt_min hr hs,fun a h₁ b h₂ => ?_⟩
  have hx := ha _ (Metric.ball_subset_ball (min_le_left _ _) h₁)
    _ (Metric.ball_subset_ball (min_le_left _ _) h₂)
  have hy := hb _ (Metric.ball_subset_ball (min_le_right _ _) h₁)
    _ (Metric.ball_subset_ball (min_le_right _ _) h₂)
  have hf (u : ℝ) := p.horizontal_exp d ((p.directions d).smul_mem u hv)
  have hg (u : ℝ) := p.vertical_exp d ((p.directions d)ᗮ.smul_mem u hw)
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),p.square,
    p.e.apply_symm_apply,p.e.apply_symm_apply]
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),p.square,
    hf,hf,dist_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hx
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),p.square,
    hg,hg,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hy
  rw [hx,hy,mul_pow,mul_pow,mul_pow,norm_add_sq_real,hw _ hv]
  ring
end Rectangle
end
end PolarHeat
