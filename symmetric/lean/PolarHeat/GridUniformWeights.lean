/-
Recover both multiplicities without specifying a positive system or simple roots.
-/
import PolarHeat.GridUnitTest
import PolarHeat.CheckedOrbits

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

theorem row_uniform (h : Basis ρ w u) (f : Arrangement R)
    (hD : ∀ α ∈ D, combine u α ∈ roots R) {γ : Row n} (hc : Closed w D B) (hr : Rises w τ γ D B) (hb : β ∈ B) :
    mult R (combine u β) = mult R (combine u γ) := by
  by_contra hn
  let T := {δ | δ ∈ B ∧ mult R (combine u δ) ≠ mult R (combine u γ)}
  have hf : T.Finite := B.finite_toSet.subset fun _ h => h.1
  obtain ⟨δ,hδ,hmax⟩ := hf.exists_maximalFor (altitude τ) T ⟨β,hb,hn⟩
  rcases hr δ hδ.1 with e|⟨α,ha,ht⟩
  · exact hδ.2 (by rw [e])
  obtain ⟨he,hd⟩ := hc δ hδ.1 α ha
  have hu : mult R (combine u (act w α δ)) = mult R (combine u δ) := by
    rw [← h.step (f.ne (hD α ha)) he,f.invariant (hD α ha)]
  rcases hd with h1|h1
  · exact ht.not_ge (hmax (show act w α δ ∈ T from ⟨h1,by rw [hu];exact hδ.2⟩) ht.le)
  have ht' : altitude τ δ < altitude τ (-act w α δ) := by rwa [altitude_neg]
  exact ht'.not_ge (hmax (show -act w α δ ∈ T from ⟨h1,by
    rw [combine_neg,mult_neg,hu];exact hδ.2⟩) ht'.le)

theorem Labels.weighted {a b : Row n} (h : Labels (roots R) u (S ++ T))
    (g : Basis ρ w u) (f : Arrangement R) (hc : Checked w τ a b D S T)
    {z : V → ℝ} (he : Function.Even z) :
    mass R z = mult R (combine u a) * total u S z + mult R (combine u b) * total u T z := by
  have hr : ∀ α ∈ D, combine u α ∈ roots R := fun _ => h.member hc.inside
  have ht (x) (hx : x ∈ roots R) : linear u (S ++ T) (atom x) = 1 := by
    obtain ⟨β,hb,rfl|rfl⟩ := (h _).mp hx
    · exact one g hc.once hb
    rw [atom_neg]
    exact one g hc.once hb
  rw [rows _ ht he,append,LinearMap.add_apply,
    factor (fun _ hv => row_uniform g f hr hc.low hc.first hv),
    factor (fun _ hv => row_uniform g f hr hc.high hc.last hv)]

end Grid
end
end PolarHeat.Dynkin
