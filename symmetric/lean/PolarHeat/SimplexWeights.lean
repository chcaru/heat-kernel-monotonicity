/-
Every unweighted simplex presentation gives an actual type A entry on these coordinates.
-/
import PolarHeat.RawDifferences

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem Differences.family (h : Arrangement R) (g : TypeA.Frame ρ p)
    (d : Differences (roots R) ρ p) : ∃ M, TypeA.Family ρ M p R := by
  have hi := g.rank
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let b := rescale ρ ∘ p
  have hv (u v) (e : u ≠ v) : b u - b v ∈ roots R :=
    (d _).mpr ⟨u,v,e,(difference_eq ..).symm⟩
  have ht (z) (hz : z ∈ roots R) : ∃ u v, u ≠ v ∧ z = b u-b v := by
    obtain ⟨u,v,e,he⟩ := (d z).mp hz
    exact ⟨u,v,e,he.trans (difference_eq ..)⟩
  have he := reciprocal_simplex g
  refine ⟨_,g,h.active.mpr (hv i j hij),?_⟩
  intro f hf hz
  simp only [difference_eq]
  exact he.row ht (fun _ _ huv => he.weights h hv huv hij) hf hz

end
end PolarHeat.Dynkin
