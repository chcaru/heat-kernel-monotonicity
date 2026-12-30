/-
Use the exact signed multiplicities to group any even diagnostic vanishing at zero.
-/
import PolarHeat.SixCell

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

lemma grouped (f : ℤ → ℝ) (he : Function.Even f) (hz : f 0 = 0) :
    ∑ s ∈ triples, f (total s) = 4*(f 1+f 2+f 3+f 4) := by
  let S : Finset ℤ := {0,1,-1,2,-2,3,-3,4,-4}
  have hb : ∀ s ∈ triples, total s ∈ S := by decide +kernel
  have ha (j : ℤ) (hj : j ∈ S) : (triples.filter fun s => total s = j).card =
      if j = 0 then 4 else 2 := by
    by_cases hu : j = 0
    · subst j;exact counts.1
    rw [if_neg hu]
    have hh : -4 ≤ j ∧ j ≤ 4 := by simp [S] at hj; omega
    rcases lt_or_gt_of_ne hu with h|h
    · obtain ⟨i,hi⟩ : ∃ i : Fin 4, j = -((i.val:ℤ)+1) :=
        ⟨⟨(-j-1).toNat,by omega⟩,by simp;omega⟩
      rw [hi];exact (counts.2 i).2
    obtain ⟨i,hi⟩ : ∃ i : Fin 4, j = (i.val:ℤ)+1 :=
      ⟨⟨(j-1).toNat,by omega⟩,by simp;omega⟩
    rw [hi];exact (counts.2 i).1
  rw [← sum_fiberwise_of_maps_to' hb f]
  simp only [sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (g := fun j => ((if j = 0 then 4 else 2:ℕ):ℝ) * f j)
    (fun j hj => by rw [ha j hj])]
  norm_num [S,he _,hz]
  ring

end Six
end
end PolarHeat.TypeA
