/-
The ascent test forces constant multiplicity and closure covers all signed roots.
-/
import PolarHeat.GridChecks

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace Model
variable (h : Model R q ρ w u D)
include h

theorem uniform {γ : Row n} (hc : Closed w D B) (hr : Rises w τ γ D B) (hb : β ∈ B) :
    mult R (combine u β) = mult R (combine u γ) := by
  by_contra hn
  let T := {δ | δ ∈ B ∧ mult R (combine u δ) ≠ mult R (combine u γ)}
  have hf : T.Finite := B.finite_toSet.subset fun _ h => h.1
  obtain ⟨δ,hδ,hmax⟩ := hf.exists_maximalFor (altitude τ) T ⟨β,hb,hn⟩
  rcases hr δ hδ.1 with e|⟨α,ha,ht⟩
  · exact hδ.2 (by rw [e])
  obtain ⟨he,hd⟩ := hc δ hδ.1 α ha
  have hu : mult R (combine u (act w α δ)) = mult R (combine u δ) := by
    rw [← h.step (h.frame.ne (h.root ha)) he,h.frame.invariant (h.root ha)]
  rcases hd with h1|h1
  · exact ht.not_ge (hmax (show act w α δ ∈ T from ⟨h1,by rw [hu];exact hδ.2⟩) ht.le)
  have ht' : altitude τ δ < altitude τ (-act w α δ) := by rwa [altitude_neg]
  exact ht'.not_ge (hmax (show -act w α δ ∈ T from ⟨h1,by
    rw [combine_neg,mult_neg,hu];exact hδ.2⟩) ht'.le)

theorem covers (ho : Odd w D) (hc : Closed w D B) (hi : ∀ α ∈ D, α ∈ B ∨ -α ∈ B)
    (hx : x ∈ roots R) : ∃ α ∈ B, x = combine u α ∨ x = -combine u α := by
  let P := fun y => ∃ α ∈ B, y = combine u α ∨ y = -combine u α
  have h0 (v) (hv : v ∈ B ∨ -v ∈ B) : P (combine u v) := by
    rcases hv with h1|h1
    · exact ⟨_,h1,Or.inl rfl⟩
    exact ⟨_,h1,Or.inr (by rw [combine_neg,neg_neg])⟩
  have hn : ∀ y, P y → P (-y) := by
    rintro _ ⟨v,hv,rfl|rfl⟩
    · exact ⟨_,hv,Or.inr rfl⟩
    exact ⟨_,hv,Or.inl (neg_neg _)⟩
  refine h.frame.orbit (P := P) ?_ (fun _ ha h2 => (h.reduced ho ha h2).elim) hn ?_ hx
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := (h.labels _).mp ha
    exact h0 _ (hi v hv)
  intro a ha y _ hy
  obtain ⟨v,hv,rfl⟩ := (h.labels _).mp ha
  obtain ⟨z,hz,hz'⟩ := hy
  obtain ⟨he,hh⟩ := hc z hz v hv
  have ht : P (reflect (combine u v) (combine u z)) := by
    rw [h.step (h.frame.ne (h.root hv)) he]
    exact h0 _ hh
  rcases hz' with rfl|rfl
  · exact ht
  rw [map_neg]
  exact hn _ ht

end Model

end Grid

end
end PolarHeat.Dynkin
