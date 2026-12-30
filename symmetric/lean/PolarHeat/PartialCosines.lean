/-
Averaging over one more axis extracts one cosine factor.
-/
import PolarHeat.AngularFlip

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {A : Packet V} {S : Finset (Fin (n+1))}

def partialCos (r : ℝ) (f : Fin (n+1) → V) (x : V) (S : Finset (Fin (n+1))) (v : V) :=
  (∏ j ∈ S, cos (phase r f x v j)) * cos (∑ j ∈ Sᶜ, phase r f x v j)

theorem step (h : Chart r f) (hi : i ∉ S) (x v : V) :
    partialCos r f x S v + partialCos r f x S (Harmonic.reflect (rescale r (f i)) v) =
      2 * partialCos r f x (insert i S) v := by
  let a := phase r f x v
  let b := phase r f x (Harmonic.reflect (rescale r (f i)) v)
  have hb : b i = -a i := by simp [a,b,phase_flip h]
  have hp : ∏ j ∈ S, cos (b j) = ∏ j ∈ S, cos (a j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [show b j = _ from phase_flip h x v i j,if_neg (by rintro rfl;contradiction)]
  have hq : ∑ j ∈ Sᶜ.erase i, b j = ∑ j ∈ Sᶜ.erase i, a j := by
    refine sum_congr rfl fun j hj => ?_
    exact (phase_flip h x v i j).trans (if_neg (mem_erase.mp hj).1.symm)
  have he : i ∈ Sᶜ := mem_compl.mpr hi
  unfold partialCos
  rw [prod_insert hi,compl_insert,hp,← sum_erase_add _ a he,← sum_erase_add _ b he,hb,hq,
    cos_add,cos_add,cos_neg,sin_neg]
  ring

end Spheres
end
end PolarHeat.ClassicalType
