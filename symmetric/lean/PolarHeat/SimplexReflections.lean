/-
The actual reflecting hyperplanes of the root list act by coordinate transpositions.
-/
import PolarHeat.CyclicMinimum
import PolarHeat.ARootSpan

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

variable {A : Packet V}

lemma Family.packet (h : Family r m e R) (hs : Simple R) (ha : A.Symmetric R) :
    ∀ i j, A.Symmetry (Harmonic.reflect (root r e i j)) := by
  refine (h.check hs (P := fun v => A.Symmetry (Harmonic.reflect v)) ?_).mp ha
  constructor
  · intro x
    simp [reflect_eq,height_eq]
  intro v
  have he : Harmonic.reflect (-v) = Harmonic.reflect v := by
    ext x
    simp [reflect_eq,height_eq,neg_div]
  rw [he]

lemma Frame.swap (h : Frame r e) (hn : i ≠ j) (k) :
    Harmonic.reflect (root r e i j) (e k) = e (Equiv.swap i j k) := by
  rw [reflect_eq,height,root,dual_middle h.pos (h.length hn),inner_sub_right,
    h.value,h.value,h.gram,h.gram,← mul_sub,sub_sub_sub_cancel_right,rescale,smul_smul]
  by_cases hk : k = i
  · subst k
    simp [hn,h.pos.ne']
  by_cases hl : k = j
  · subst k
    simp [hn.symm,h.pos.ne']
  simp [hk,hl,Equiv.swap_apply_of_ne_of_ne hk hl]

end
end PolarHeat.TypeA
