/-
A symmetry-invariant covering relation normalizes deck transformations. Connectedness gives commutation.
-/
import PolarHeat.TransvectionConnected

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections

omit [MetricSpace X] in
theorem normalizes (b : PreservesFibers p S) {f : A → A}
    (hf : Continuous f) (hp : ∀ y, p (f y) = p y)
    {e : A ≃ᵢ A} (he : e ∈ transvections S) :
    Continuous (e ∘ f ∘ e.symm) ∧ ∀ x, p ((e ∘ f ∘ e.symm) x) = p x := by
  refine ⟨e.continuous.comp (hf.comp e.symm.continuous),fun x => ?_⟩
  exact ((b.action he _ _).mpr (hp (e.symm x))).trans (congrArg p (e.apply_symm_apply x))

theorem centralizes (h : PointReflections S) [PreconnectedSpace A]
    (c : IsCoveringMap p) (b : PreservesFibers p S) {f : A → A}
    (hf : Continuous f) (hp : ∀ y, p (f y) = p y)
    {e : A ≃ᵢ A} (he : e ∈ transvections S) (x : A) : e (f x) = f (e x) := by
  haveI := isPreconnected_iff_preconnectedSpace.mp h.connected.2
  let u := fun g : transformations S => g.val (f x)
  let v := fun g : transformations S => f (g.val x)
  have hu : Continuous u := (continuous_apply _).comp continuous_subtype_val
  have hv : Continuous v := hf.comp ((continuous_apply _).comp continuous_subtype_val)
  have hvu : p ∘ u = p ∘ v := by
    funext ⟨g,hg⟩
    obtain ⟨w,hw,rfl⟩ := hg
    exact ((b.action hw _ _).mpr (hp x)).trans (hp _).symm
  have eq := c.eq_of_comp_eq hu hv hvu ⟨id,1,Subgroup.one_mem _,rfl⟩ rfl
  exact congrFun eq ⟨e,e,he,rfl⟩

end PointReflections
end
end PolarHeat.Riemann
