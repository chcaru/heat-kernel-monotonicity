/-
Exact sorted digits, trace and multiplicities of the twenty triple sums, evaluated in the kernel.
-/
import PolarHeat.CyclicTerms

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Six

def digits : Fin 6 → ℤ := ![3,1,0,0,-1,-3]

def triples := powersetCard 3 (univ : Finset (Fin 6))
def total (s : Finset (Fin 6)) := ∑ i ∈ s, digits i

theorem ordered : Antitone digits := by
  intro a b
  revert a b
  decide

lemma total_digits : ∑ i, digits i = 0 := by decide

set_option maxHeartbeats 500000 in
theorem counts :
    (triples.filter fun s => total s = 0).card = 4 ∧
      ∀ j : Fin 4, (triples.filter fun s => total s = (j.val:ℤ)+1).card = 2 ∧
        (triples.filter fun s => total s = -((j.val:ℤ)+1)).card = 2 := by
  decide +kernel

end Six
end
end PolarHeat.TypeA
