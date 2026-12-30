/-
Central isometries and the points fixed under connected transvection isotropy.
-/
import PolarHeat.ConnectedTransvections
import PolarHeat.CoweightLattice

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {a : V → X} {σ : X → X ≃ᵢ X}

/-- Translations by coweights on a symmetric space. The action and the fixed
point assertion both use the isometries of the ambient space. -/
structure CentralAction (Q : ι → Factor V) (Λ : Submodule ℤ V) (a : V → X)
    (σ : X → X ≃ᵢ X) where
  central : CentralForm Q Λ
  move : V → X → X
  iso : ∀ z ∈ coweights Q, Isometry (move z)
  chart : ∀ z ∈ coweights Q, ∀ x, move z (a x) = a (x+z)
  zero : ∀ x, move 0 x = x
  add : ∀ z ∈ coweights Q, ∀ w ∈ coweights Q, ∀ x, move z (move w x) = move (z+w) x
  free : ∀ z ∈ coweights Q, ∀ w ∈ coweights Q, ∀ x, move z x = move w x ↔ z-w ∈ Λ
  reverses : ∀ z ∈ coweights Q, ∀ x y, σ x (move z y) = move (-z) (σ x y)
  fixed : ∀ y, (∀ u ∈ connectedIsotropy σ (a 0), u y = y) → ∃ z ∈ coweights Q, a z = y

namespace CentralAction

variable (d : CentralAction Q Λ a σ) {x y : X} {z w : V}

def isom (hz : z ∈ coweights Q) : X ≃ᵢ X where
  toFun := d.move z
  invFun := d.move (-z)
  left_inv x := by rw [d.add _ (Submodule.neg_mem _ hz) _ hz,neg_add_cancel,d.zero]
  right_inv x := by rw [d.add _ hz _ (Submodule.neg_mem _ hz),add_neg_cancel,d.zero]
  isometry_toFun := d.iso _ hz

lemma stabilizes (hz : z ∈ coweights Q) (x : X) : d.move z x = x ↔ z ∈ Λ := by
  simpa only [d.zero,sub_zero] using d.free _ hz 0 (Submodule.zero_mem _) x

lemma translates (hz : z ∈ coweights Q) : d.move z (a 0) = a z := by
  rw [d.chart _ hz,zero_add]

lemma commutes (hz : z ∈ coweights Q) {e : X ≃ᵢ X} (he : e ∈ transvections σ) (x : X) :
    e (d.move z x) = d.move z (e x) := by
  suffices e ∈ Subgroup.centralizer {d.isom hz} from
    DFunLike.congr_fun (this _ rfl).symm x
  refine (Subgroup.closure_le _).mpr ?_ he
  rintro _ ⟨u,v,rfl⟩
  rintro _ rfl
  ext y
  change d.move z (σ u (σ v y)) = σ u (σ v (d.move z y))
  rw [d.reverses _ hz,d.reverses _ (Submodule.neg_mem _ hz),neg_neg]

include d in
theorem fixed_iff (y : X) : (∀ u ∈ connectedIsotropy σ (a 0), u y = y) ↔
    ∃ z ∈ coweights Q, a z = y := by
  refine ⟨d.fixed _,?_⟩
  rintro ⟨z,hz,rfl⟩ u hu
  have hs : connectedIsotropy σ (a 0) ⊆
      {v | ∃ e ∈ transvections σ, e (a 0) = a 0 ∧ v = e} := connectedComponentIn_subset _ _
  obtain ⟨e,he,h,rfl⟩ := hs hu
  rw [← d.translates hz,d.commutes hz he,h]

end CentralAction
end
end PolarHeat.Riemann
