/-
Construct fundamental weights and their Gram matrix directly from the E diagram.
-/
import PolarHeat.OrbitCertificate

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}


def vertex (i : Fin n) : Row n := fun j => if j=i then 1 else 0

def weights (T : Table n) (a : Fin n → V) (i : Fin n) :=
  (T.δ:ℝ)⁻¹ • combine a (T.M i)

def lattice (a : Fin n → V) := Submodule.span ℤ (Set.range a)

structure Diagram (r : ℝ) (a : Fin n → V) : Prop where
  pos : 0 < r
  span : space a = ⊤
  gram : ∀ i j, ⟪a i,a j⟫ = r * (cartan i j:ℝ)

lemma vertex_value (a : Fin n → V) (i) : combine a (vertex i) = a i := by
  simp [combine,vertex,ite_smul]

lemma combine_neg (a : Fin n → V) (l : Row n) : combine a (-l) = -combine a l := by
  simp [combine,Finset.sum_neg_distrib]

lemma combine_mem (a : Fin n → V) (l : Row n) : combine a l ∈ lattice a := by
  apply Submodule.sum_mem
  intro i _
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact (lattice a).smul_mem (l i) (Submodule.subset_span (Set.mem_range_self _))

namespace Diagram
variable (h : Diagram r a)
include h

lemma self (i) : ‖a i‖^2 = 2*r := by
  rw [← real_inner_self_eq_norm_sq,h.gram,cartan_self,Int.cast_ofNat,mul_comm]

lemma evaluation (l : Row n) (i) :
    ⟪a i,combine a l⟫ = r * (dynkin l i:ℝ) := by
  simp only [combine,inner_sum,real_inner_smul_right,h.gram,dynkin_eq,Int.cast_sum,Int.cast_mul,
    mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma frame (ht : T.Checked) (ho : Orbits T) : Frame r a (weights T a) := by
  refine ⟨h.pos,h.self,?_,h.span⟩
  intro i j
  rw [label,weights,rescale,real_inner_smul_right,real_inner_smul_left,h.evaluation,
    ho.dual,inv_mul_cancel_left₀ h.pos.ne']
  split
  · simp [ht.δpos.ne']
  simp

lemma gram_dual (ht : T.Checked) (ho : Orbits T) (i j) :
    ⟪weights T a i,weights T a j⟫ = r * (T.M i j:ℝ)/T.δ := by
  conv_lhs => lhs;rw [weights]
  rw [real_inner_smul_left,(h.frame ht ho).combination]
  ring

end Diagram
end
end PolarHeat.Exceptional
