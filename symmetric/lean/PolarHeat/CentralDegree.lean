/-
Identify each fiber of a marked quotient with the period quotient.
-/
import PolarHeat.CentralKernel

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {a : V → X} {σ : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q Λ a σ) {x y : X} {z w : V}
    {Y : Type} {p : X → Y} {L : Submodule ℤ V}

/-- The covering degree is the index of the period enlargement. -/
theorem degree (hi : L ≤ coweights Q) (hf : d.Fibers L p) (x : X) :
    ∃ e : (L ⧸ Λ.comap L.subtype) ≃ {y // p y = p x},
      ∀ v : L, (e ((Λ.comap L.subtype).mkQ v)).val = d.move v x := by
  let K := Λ.comap L.subtype
  choose s hs using K.mkQ_surjective
  let f : (L ⧸ K) → {y // p y = p x} := fun b =>
    ⟨d.move (s b) x,(hf x _).mpr ⟨_,(s b).property,rfl⟩⟩
  have he (a b : L) : d.move a x = d.move b x ↔ K.mkQ a = K.mkQ b :=
    (d.free _ (hi a.property) _ (hi b.property) x).trans (Submodule.Quotient.eq K).symm
  have hm (v : L) : (f (K.mkQ v)).val = d.move v x := (he _ _).mpr (hs _)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hm⟩
  · intro a b h
    exact (hs a).symm.trans (((he (s a) (s b)).mp (congrArg Subtype.val h)).trans (hs b))
  rintro ⟨y,hy⟩
  obtain ⟨v,hv,rfl⟩ := (hf _ _).mp hy
  exact ⟨_,Subtype.ext (hm ⟨v,hv⟩)⟩

end CentralAction
end
end PolarHeat.Riemann
