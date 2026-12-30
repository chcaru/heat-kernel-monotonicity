/-
Pull central isometries back along a signed identification of the root data.
-/
import PolarHeat.CentralAction
import PolarHeat.MatchedInvariantFunctions

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Harmonic Riemann Stratum
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)

variable (c : ∀ v, v ∈ Λ ↔ A v ∈ L)

open Harmonic.Alcove

include r in
omit [Fintype ι] [Fintype κ] in
lemma transport_coweights {z : V} (hz : z ∈ coweights Q) : A z ∈ coweights P := by
  intro j
  obtain ⟨i,rfl⟩ := r.index.surjective j
  obtain ⟨n,hn⟩ := hz i
  have he := (A.inner_map_map z (Q i).a).trans hn
  rcases r.sign i with e|e
  · exact ⟨n,by rwa [e] at he⟩
  rw [e,inner_neg_right] at he
  exact ⟨-n,by rw [Int.cast_neg,← he,neg_neg]⟩

end JacobiFrame.RootMatch

open Harmonic.Alcove JacobiFrame

omit [Fintype ι] [Fintype κ] in
def Riemann.CentralAction.pull {a : W → X} {σ : X → X ≃ᵢ X} (d : CentralAction P L a σ)
    (r : RootMatch Q P A) (c : ∀ v, v ∈ Λ ↔ A v ∈ L) (p : CentralForm Q Λ) :
    CentralAction Q Λ (a ∘ A) σ where
  central := p
  move z := d.move (A z)
  iso _ hz := d.iso _ (r.transport_coweights hz)
  chart _ hz x := by rw [Function.comp_apply,d.chart _ (r.transport_coweights hz),
    Function.comp_apply,map_add]
  zero x := by rw [map_zero,d.zero]
  add z hz w hw x := by rw [d.add _ (r.transport_coweights hz) _ (r.transport_coweights hw),map_add]
  free z hz w hw x := by rw [d.free _ (r.transport_coweights hz) _ (r.transport_coweights hw),c,map_sub]
  reverses z hz x y := by rw [d.reverses _ (r.transport_coweights hz),map_neg]
  fixed y hy := by
    rw [Function.comp_apply,map_zero] at hy
    obtain ⟨z,hz,rfl⟩ := d.fixed _ hy
    exact ⟨_,r.symm.transport_coweights hz,by simp⟩

end
end PolarHeat
