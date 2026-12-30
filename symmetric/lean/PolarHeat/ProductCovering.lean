/-
Uniform local isometry of a finite product of metric coverings.
-/
import PolarHeat.ProductFiber

open Filter Set Metric Function Finset Real
open scoped Topology

namespace PolarHeat
noncomputable section

namespace MetricProduct
variable {ι : Type} [Fintype ι] {A B : ι → Type} [∀ i, MetricSpace (A i)]
    [∀ i, MetricSpace (B i)] {X : Type} [MetricSpace X]

variable (P : MetricProduct X B) {p : ∀ i, A i → B i}
    (c : ∀ i, Covering (p i))
include c

theorem covering (hx : PolarHeat.Joined X) : Covering (P.down p) := by
  choose r hr he _ using fun i => (c i).charts
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d < r i := by
    rw [eventually_all]
    exact fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i))
  obtain ⟨d,hd,hs⟩ := (Eventually.and (eventually_mem_nhdsWithin) h).exists
  refine ⟨P.onto c,joined (fun i => (c i).upstairs),hx,d,hd,?_,?_⟩
  · intro x y hxy
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [P.pythagoras,square]
    refine sum_congr rfl fun i _ => ?_
    rw [e_down,e_down,he i _ _ ((PiLp.dist_apply_le x y i).trans_lt (hxy.trans (hs i)))]
  intro a x hax
  obtain ⟨b,hb,e⟩ := P.lift_down c a x
  exact ⟨b,hb,e.trans_lt hax⟩

end MetricProduct
end
end PolarHeat
