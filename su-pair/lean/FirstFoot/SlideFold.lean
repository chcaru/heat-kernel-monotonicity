/-
Change labels in the reflected centers and in the initial-fold estimates.
-/
import FirstFoot.SlideMass

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n p : ℕ} {X : ℤ → ℝ} {a : ℤ} {T : ℝ}

theorem slide_center (X : ℤ → ℝ) (p a i : ℤ) :
    pairCenter (slide p X) a i = pairCenter X (a+2*p) (i+p) := by
  unfold pairCenter slide
  rw [show a+2*p-(i+p)=a-i+p by ring]

theorem Folded.slide (hf : Folded n X (a+2*p)) : Folded n (FirstFoot.slide p X) a := by
  intro i hi j hj hij
  have hi' := mem_reps.mp hi
  have hj' := mem_reps.mp hj
  rw [slide_center,slide_center]
  exact hf.ordered (by omega) (by omega) (by omega)

namespace Motion

variable (m : Motion n (p+1))

theorem local_fold (ht : 0 < T) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    Folded n (m.localX T) a := by
  have hn := m.turn.index
  exact (m.folded (a := a+2*p) (by omega) (by omega) ht).slide

theorem local_speed (ht : 0 < T) :
    2*m.turn.val < pairCenter (m.localV T) 1 1 := by
  have he := m.edge_speed ht
  unfold axis at he
  rw [localV,slide_center,show 1+(p:ℤ) = ↑(p+1:ℕ) by omega,
    show 1+2*(p:ℤ) = 2*↑(p+1:ℕ)-1 by omega]
  exact he

end Motion

end
end HeatKernel.FirstFoot
