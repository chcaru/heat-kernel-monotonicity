/-
Checking that the three nearest periods are on distinct sheets.
-/
import PolarHeat.ContactTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

lemma Triple.location {Q : Submodule ℤ V} {v q : V} [DecidableEq V]
    (h : Triple L q v w) (hv : v ∉ Q) (hw : w ∉ Q) (hd : v-w ∉ Q) :
    Location L Q q {0,v,w} := by
  refine ⟨h.center,fun z => by simp [h.points],?_⟩
  intro c hc y hy he
  simp only [mem_insert,mem_singleton] at hc hy
  rcases hc with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · rfl
  · exact (hv (by simpa using he)).elim
  · exact (hw (by simpa using he)).elim
  · exact (hv (by simpa using Q.neg_mem he)).elim
  · rfl
  · exact (hd (by simpa using Q.neg_mem he)).elim
  · exact (hw (by simpa using Q.neg_mem he)).elim
  · exact (hd he).elim
  rfl

lemma Triple.sum {q v : V} [DecidableEq V] (h : Triple L q v w) (f : V → ℝ) :
    ∑ c ∈ ({0,v,w} : Finset V), f c = f 0 + (f v + f w) := by
  simp [h.first.symm,h.second.symm,h.sep]
end
end PolarHeat
