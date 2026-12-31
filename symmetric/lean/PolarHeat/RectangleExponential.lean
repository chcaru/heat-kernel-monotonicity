/-
Continue the coordinate equality from short logs to the whole tangent space.
-/
import PolarHeat.CoordinateGeodesic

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

theorem coordinates [CompactSpace X] (S : Symmetries X)
    (hv : v ∈ p.directions d) (hw : w ∈ (p.directions d)ᗮ) :
    p.e (q.exp (v+w)) = ((p.e (q.exp v)).1,(p.e (q.exp w)).2) := by
  have h := (q.ray (v+w)).determined (p.mixed_geodesic d hv hw) S
    (by simp [q.zero])
  have hs (u : T) : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • u‖ < d.r := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hc : Continuous (fun t : ℝ => ‖t • u‖) := by fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using d.pos))
  have he := h (by
    filter_upwards [hs v,hs w,hs (v+w)] with t ha hb hc
    rw [smul_add] at hc ⊢
    exact (p.e.eq_symm_apply).mpr (p.small_sum d ((p.directions d).smul_mem t hv)
      ((p.directions d)ᗮ.smul_mem t hw) ha hb hc))
  simpa using congrArg p.e (congrFun he 1)
end Rectangle
end
end PolarHeat
