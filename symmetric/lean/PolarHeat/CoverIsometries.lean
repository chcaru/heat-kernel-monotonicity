/-
A lift between intrinsic metric covers is short. A homeomorphism over the base is an isometry.
-/
import PolarHeat.LengthContraction

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace LocalCover

variable {B : Type} [MetricSpace B] {q : B → X}

lemma nonexpansive (c : LocalCover p) (d : LocalCover q)
    (j : PolarHeat.Joined A) {f : A → B} (u : Continuous f) (e : q ∘ f = p) (x y : A) :
    dist (f x) (f y) ≤ dist x y := by
  refine short_of_local j u (fun z => ?_) x y
  obtain ⟨r,hr,hu⟩ := c.2.2 z
  obtain ⟨s,hs,hv⟩ := d.2.2 (f z)
  filter_upwards [ball_mem_nhds z hr,u.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (f z) hs)] with w hw hw'
  rw [← hv (f z) (mem_ball_self hs) (f w) hw',
    show q (f z) = p z from congrFun e _,show q (f w) = p w from congrFun e _,
    hu z (mem_ball_self hr) w hw]

theorem over (c : LocalCover p) (d : LocalCover q) (j : PolarHeat.Joined A)
    (k : PolarHeat.Joined B) (f : A ≃ₜ B) (e : q ∘ f = p) : Isometry f := by
  have b : p ∘ f.symm = q := by
    rw [← e]
    ext x
    exact congrArg q (f.apply_symm_apply x)
  apply Isometry.of_dist_eq
  intro x y
  refine le_antisymm (c.nonexpansive d j f.continuous e x y) ?_
  simpa only [Homeomorph.symm_apply_apply] using
    d.nonexpansive c k f.symm.continuous b (f x) (f y)

end LocalCover
end
end PolarHeat.Riemann
