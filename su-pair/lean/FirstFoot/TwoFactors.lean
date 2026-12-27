/-
Any two distinct sites can be separated from the infinite convolution.
-/
import FirstFoot.TwoTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def HasTwo (p u v : IntegerLaw) := ∃ q : IntegerLaw, p = u.plus (v.plus q)

theorem HasTwo.symm {p u v : IntegerLaw} (h : HasTwo p u v) : HasTwo p v u := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,hq.trans (plus_left_comm _ _ _)⟩

theorem HasTwo.extend {p u v : IntegerLaw} (h : HasTwo p u v) (r : IntegerLaw) :
    HasTwo (p.plus r) u v := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.plus r,by rw [hq,plus_assoc,plus_assoc]⟩

theorem separate {p u v w z : IntegerLaw} (h : HasTwo p (u.plus w) (v.plus z)) :
    HasTwo p u v := by
  obtain ⟨q,hq⟩ := h
  refine ⟨w.plus (z.plus q),?_⟩
  rw [hq,plus_assoc,plus_assoc v z,plus_left_comm w v]

namespace Active

variable {u v : ℕ → IntegerLaw} (hu : Active u) (hv : Active v)
include hu

theorem two {i j : ℕ} (hij : i ≠ j) : HasTwo hu.law (u i) (u j) := by
  refine ⟨((hu.omit i).omit j).law,?_⟩
  rw [hu.take_out i,(hu.omit i).take_out j,show omitAt u i j = u j from if_neg hij.symm]

include hv

theorem two_pos {i j : ℕ} (hij : i ≠ j) :
    HasTwo (hu.plus hv).law (u i) (u j) :=
  separate ((hu.plus hv).two hij)

theorem two_neg {i j : ℕ} (hij : i ≠ j) :
    HasTwo (hu.plus hv).law (v i) (v j) := by
  have h : HasTwo (hu.plus hv).law ((u i).plus (v i)) ((u j).plus (v j)) :=
    (hu.plus hv).two hij
  rw [plus_swap (u i),plus_swap (u j)] at h
  exact separate h

theorem two_cross (i j : ℕ) : HasTwo (hu.plus hv).law (u i) (v j) := by
  by_cases he : i = j
  · subst j
    refine ⟨((hu.plus hv).omit i).law,?_⟩
    exact ((hu.plus hv).take_out i).trans (plus_assoc _ _ _)
  have h : HasTwo (hu.plus hv).law ((u i).plus (v i)) ((u j).plus (v j)) :=
    (hu.plus hv).two he
  rw [plus_swap (u j)] at h
  exact separate h

theorem two_labels {i j : ℤ} (hij : i ≠ j) :
    HasTwo (hu.plus hv).law (joinTails u v i) (joinTails u v j) := by
  revert i j
  apply cases_label
  · intro i
    apply cases_label
    · intro j hj
      rw [join_pos,join_pos]
      exact hu.two_pos hv (by omega)
    intro j _
    rw [join_pos,join_neg]
    exact hu.two_cross hv i j
  intro i
  apply cases_label
  · intro j _
    rw [join_neg,join_pos]
    exact (hu.two_cross hv j i).symm
  intro j hj
  rw [join_neg,join_neg]
  exact hu.two_neg hv (by omega)

end Active

end IntegerLaw

end
end HeatKernel.FirstFoot
