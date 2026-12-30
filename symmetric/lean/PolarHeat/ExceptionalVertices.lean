/-
Recover the normalized alcove vertices and perpendicular-foot interpolation parameters.
-/
import PolarHeat.OrbitDerivative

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

open Harmonic

def corner (T : Table n) (w : Fin n → V) (i : Fin n) := (T.θ i:ℝ)⁻¹ • w i

def parameter (T : Table n) := T.e.c * (T.e.u:ℝ) / T.e.N
def chord (T : Table n) (w : Fin n → V) := corner T w T.e.j - corner T w T.e.i

theorem Table.Checked.chord_eq (ht : T.Checked) (w : Fin n → V) :
    chord T w = ((T.e.c:ℝ)*T.e.b)⁻¹ • T.e.direction w := by
  have hc : 0 < (T.e.c:ℝ) := by exact_mod_cast ht.edge.cpos
  have hb : 0 < (T.e.b:ℝ) := by exact_mod_cast ht.edge.bpos
  rw [chord,corner,corner,ht.right,ht.left,Position.direction,smul_sub,smul_smul,smul_smul]
  congr 2 <;> field_simp

theorem Table.Checked.foot_eq (ht : T.Checked) (w : Fin n → V) :
    T.e.point w = parameter T • corner T w T.e.i + (1-parameter T) • corner T w T.e.j := by
  have hc : 0 < (T.e.c:ℝ) := by exact_mod_cast ht.edge.cpos
  have hb : 0 < (T.e.b:ℝ) := by exact_mod_cast ht.edge.bpos
  have hn := ht.edge.number
  have hv : 1-parameter T = T.e.b * (T.e.v:ℝ) / T.e.N := by
    unfold parameter
    field_simp
    linarith [ht.edge.face_eq]
  rw [hv,parameter,corner,corner,ht.right,ht.left,Position.point,smul_add]
  simp only [smul_smul]
  congr 2 <;> field_simp

end
end PolarHeat.Exceptional
