/-
Extract one entire finite level of the heat expansion, without splitting tied eigenspaces.
-/
import PolarHeat.ExtractLevels

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {ι : Type} {D : Spectrum V ι} {r t : ℝ} {x u v : V}
    {L : Submodule ℤ V} {κ : Type} [Fintype κ] {R : κ → Factor V}


namespace Spectrum
variable (D : Spectrum V ι)

omit [InnerProductSpace ℝ V] in
lemma finite_at (r : ℝ) : (D.rate ⁻¹' {r}).Finite :=
  (D.finite r).subset fun _ h => le_of_eq h

def indices (r : ℝ) := (D.finite_at r).toFinset

omit [InnerProductSpace ℝ V] in
@[simp] lemma indices_iff (i : ι) : i ∈ D.indices r ↔ D.rate i = r := by
  simp [indices]

omit [InnerProductSpace ℝ V] in
lemma Extracts.congr {f F G : ℝ → ℝ} {S : Spectrum V ι}
    (a : D.Extracts f F) (e : D.rate = S.rate) (h : ∀ r, F r = G r) : S.Extracts f G := by
  rw [← funext h]
  exact ⟨e ▸ a.1,a.2⟩

variable [FiniteDimensional ℝ V]

lemma indices_step (b : ℝ × V) (r : ℝ) : (D.step b).indices r = D.indices r := by
  ext; simp [step]

def layer (r : ℝ) (x : V) := ∑ i ∈ D.indices r, D.mode x i

lemma layer_mass (r : ℝ) (x : V) : D.layer r x = (D.series x).mass r := by
  change _ = ∑' i : D.rate ⁻¹' {r},D.mode x i
  have e (s : Finset ι) : (∑ i ∈ s, D.mode x i) = ∑' i : (s : Set ι), D.mode x i :=
    (s.tsum_subtype (D.mode x)).symm
  rw [layer,e,indices,Set.Finite.coe_toFinset]

lemma extract (x : V) : D.Extracts (fun t => D.profile t x) (fun r => D.layer r x) := by
  constructor
  · intro r hr
    change D.layer r x = 0
    rw [layer_mass]
    exact (D.series x).mass_zero _ (fun i he => hr ⟨i,he⟩)
  intro t ht
  simpa only [D.layer_mass,D.value ht] using (D.series x).grouped ht

end Spectrum
end
end PolarHeat
