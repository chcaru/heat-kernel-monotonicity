/-
Deform representatives through a connected stabilizer at fixed endpoint.
-/
import PolarHeat.RayClasses
import PolarHeat.SliceCoroot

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
variable [CompactSpace X] {v w z : T}

variable [FiniteDimensional ℝ T]

theorem related_family {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    {f g : Z → T} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, q.exp (f z) = q.exp (g z)) (z : Z)
    (hz : q.Related (f z) (g z)) (t : Z) : q.Related (f t) (g t) := by
  obtain ⟨d⟩ := q.normal
  obtain ⟨m⟩ := d.interpolation
  have hc := m.clopen (fun a => q.radialPath (f a))
    (fun a => (q.radialPath (g a)).cast rfl (he a))
    (q.exp_cont.comp (continuous_snd.subtype_val.smul (hf.comp continuous_fst)))
    (q.exp_cont.comp (continuous_snd.subtype_val.smul (hg.comp continuous_fst)))
  have hh := hc.eq_univ ⟨z,hz.paths _⟩
  exact ⟨he t,hh.ge (mem_univ t)⟩

theorem related_isotropy (G : M.Isotropy) (hc : IsPreconnected G.carrier)
    (fixes : ∀ U ∈ G.carrier, U (M.point v) = M.point v)
    (hu : U ∈ G.carrier) : q.Related (M.action U v) v := by
  haveI : PreconnectedSpace G.carrier := isPreconnected_iff_preconnectedSpace.mp hc
  have he (u : G.carrier) : q.exp (M.action u v) = q.exp v := q.inj (by
    rw [q.image,q.image,M.point_action (G.subset u.2),fixes _ u.2])
  apply q.related_family ((M.continuous_action v).comp continuous_subtype_val) continuous_const
    he ⟨1,G.one⟩ _ ⟨U,hu⟩
  simp only [Function.comp_apply,M.action_one]
  exact Related.refl _ _

end Orbit
end SymmetricPair
end
end PolarHeat
