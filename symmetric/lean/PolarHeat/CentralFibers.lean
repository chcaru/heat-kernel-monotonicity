/-
On a metric cover the connected transvection stabilizer fixes the entire fiber.
-/
import PolarHeat.CentralAction
import PolarHeat.SymmetryLift

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {a : V → X} {σ : X → X ≃ᵢ X}

variable {Y : Type} {p : X → Y} {x y : X}

/-- A symmetry takes each fiber of the projection bijectively onto another fiber. -/
def PreservesFibers (p : X → Y) (σ : X → X ≃ᵢ X) : Prop :=
  ∀ u x y, p (σ u x) = p (σ u y) ↔ p x = p y

theorem PreservesFibers.action (h : PreservesFibers p σ) {g : X ≃ᵢ X}
    (hg : g ∈ transvections σ) : ∀ x y, p (g x) = p (g y) ↔ p x = p y := by
  induction hg using Subgroup.closure_induction with
  | mem _ he =>
    obtain ⟨u,v,rfl⟩ := he
    exact fun _ _ => (h u _ _).trans (h v _ _)
  | one => exact fun _ _ => Iff.rfl
  | mul _ _ _ _ hu hv => exact fun _ _ => (hu _ _).trans (hv _ _)
  | inv g _ ih =>
    intro x y
    change p (g.symm x) = p (g.symm y) ↔ _
    simpa only [IsometryEquiv.apply_symm_apply] using (ih (g.symm x) (g.symm y)).symm

variable [MetricSpace Y]

theorem PreservesFibers.fiber_fixed (h : PreservesFibers p σ) (c : Covering p)
    (he : p y = p x) : ∀ u ∈ connectedIsotropy σ x, u y = y := by
  haveI : PreconnectedSpace (connectedIsotropy σ x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let f := fun u : connectedIsotropy σ x => u.val y
  have hf : Continuous f := (continuous_apply y).comp continuous_subtype_val
  have hi : id ∈ connectedIsotropy σ x :=
    mem_connectedComponentIn ⟨1,Subgroup.one_mem _,rfl,rfl⟩
  have eq : f = fun _ => y := by
    apply c.agree hf continuous_const ⟨⟨id,hi⟩,rfl⟩
    rintro ⟨u,hu⟩
    have hs : connectedIsotropy σ x ⊆
        {v | ∃ e ∈ transvections σ, e x = x ∧ v = e} := connectedComponentIn_subset _ _
    obtain ⟨g,hg,hx,rfl⟩ := hs hu
    change p (g y) = p y
    rw [(h.action hg _ _).mpr he,hx,he]
  exact fun u hu => congrFun eq ⟨u,hu⟩

theorem Reflections.preserves {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [CompactSpace X] (R : Reflections E X) (c : Covering p)
    (S : Symmetries Y) : PreservesFibers p R.s := by
  intro u x y
  change p (R.metric.flip u x) = p (R.metric.flip u y) ↔ _
  rw [c.respects R.metric S,c.respects R.metric S]
  exact (S.isometry _).injective.eq_iff

theorem Reflections.transitive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [CompactSpace X] (R : Reflections E X) (x y : X) :
    ∃ e ∈ transvections R.s, e x = y := by
  obtain ⟨γ,hγ,rfl,rfl⟩ := R.joined x y
  refine ⟨_,Subgroup.subset_closure ⟨γ (1/2),γ 0,rfl⟩,?_⟩
  rw [IsometryEquiv.mul_apply,(R.point _).1]
  exact R.metric.midpoint hγ

end
end PolarHeat.Riemann
