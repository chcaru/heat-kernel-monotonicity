/-
On an integral orbit the symmetrized row and the directed row give equal averages.
-/
import PolarHeat.SymmetricAction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

lemma average_sum {J : Type} (s : Finset J) (v : V) (f : J → V → ℝ) :
    average R v (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, average R v (f j) := by
  rw [show (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
    funext fun x => (Finset.sum_apply ..).symm,map_sum]

lemma average_scale (v : V) (c : ℝ) (g : V → ℝ) :
    average R v (fun x => c * g x) = c * average R v g :=
  map_smul (average R v) c g

lemma average_add (v : V) (g h : V → ℝ) :
    average R v (fun x => g x + h x) = average R v g + average R v h :=
  map_add (average R v) g h

lemma average_congr (hu : ∀ x ∈ orbit R u, g x = h x) : average R u g = average R u h :=
  congrArg (sizeInv R * ·) (sum_congr rfl (fun k _ => hu (k.val u) ⟨k,rfl⟩))

lemma average_reverse (p : CentralForm R L) (hu : integerOn L u) (i : ι) (g : V → ℝ) :
    average R u (fun v => edges v g (R i).a) =
      average R u (fun v => |⟪v,(R i).a⟫| * row (R i).a v g) := by
  let a := (R i).a
  let d := fun v => |⟪v,a⟫| * row a v g
  let k := generator R i
  have he : average R u (fun v => edges v g a) =
      average R u (fun v => (1/2:ℝ) * (d v + (d ∘ k.val) v)) := by
    refine average_congr fun v hv => ?_
    have hx := orbit_integral p hu hv
    change edges v g a = (1/2:ℝ) * (d v + d (reflect a v))
    unfold d edges
    rw [reverse_row (root_height p hx (show a ∈ roots R from ⟨i,.inl rfl⟩)),reflect_pair,abs_neg]
    ring
  rw [he,average_scale,average_add,average_comp]
  change (1/2:ℝ)*(average R u d+average R u d) = average R u d
  ring

end
end PolarHeat.Harmonic
