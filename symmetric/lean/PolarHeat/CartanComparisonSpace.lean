/-
Adjoin the odd generators to the even span. This direct sum is the graph used to compare conjugation.
-/
import PolarHeat.CartanEvenAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

def diag (v : T) : Op H × Op G := (L.P v,R.P v)

def graph : Submodule ℝ (Op H × Op G) where
  carrier := {Z | ∃ v, Z - L.diag R v ∈ L.even R}
  zero_mem' := ⟨0,by simp [diag];exact (L.even R).zero_mem⟩
  add_mem' := by
    rintro Z W ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,?_⟩
    have h : L.diag R (x+y) = L.diag R x + L.diag R y := by simp [diag,Prod.mk_add_mk]
    rw [h,add_sub_add_comm]
    exact (L.even R).add_mem hx hy
  smul_mem' := by
    rintro t Z ⟨x,hx⟩
    refine ⟨t • x,?_⟩
    have h : L.diag R (t • x) = t • L.diag R x := by ext <;> simp [diag]
    rw [h,← smul_sub]
    exact (L.even R).smul_mem t hx

lemma graph_mem (v : T) : (L.P v,R.P v) ∈ L.graph R :=
  ⟨v,by rw [diag,sub_self];exact (L.even R).zero_mem⟩

lemma graph_swap {Z : Op H × Op G} (h : Z ∈ L.graph R) : Z.swap ∈ R.graph L := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,L.even_swap R hv⟩

end System

end CartanMatrix
end
end PolarHeat
