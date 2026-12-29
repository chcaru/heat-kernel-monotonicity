/-
Integer coordinates in the simple coroot basis and a scaled direction on an edge between two fundamental vertices.
-/
import PolarHeat.OpenEdge

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}


abbrev Row (n : ℕ) := Fin n → ℤ

def combine (a : Fin n → V) (b : Row n) := ∑ k, (b k : ℝ) • a k

structure Position (n : ℕ) where
  i : Fin n
  j : Fin n
  c : ℤ
  b : ℤ
  u : ℤ
  v : ℤ
  N : ℤ

namespace Position

variable (e : Position n)

def height (l : Row n) : ℤ := e.u * l e.i + e.v * l e.j
def change (l : Row n) : ℤ := e.c * l e.j - e.b * l e.i

def point (w : Fin n → V) :=
  (e.N:ℝ)⁻¹ • ((e.u:ℝ) • w e.i + (e.v:ℝ) • w e.j)
def direction (w : Fin n → V) :=
  (e.c:ℝ) • w e.j - (e.b:ℝ) • w e.i

def bounded (l : Row n) := 0 ≤ l e.i ∧ l e.i ≤ e.c ∧ 0 ≤ l e.j ∧ l e.j ≤ e.b

structure Valid : Prop where
  distinct : e.i ≠ e.j
  cpos : 0 < e.c
  bpos : 0 < e.b
  upos : 0 < e.u
  vpos : 0 < e.v
  npos : 0 < e.N
  face : e.c*e.u + e.b*e.v = e.N

instance (l : Row n) : Decidable (e.bounded l) := by unfold bounded; infer_instance

end Position

lemma Frame.combination (h : Frame r a w) (l : Row n) (k : Fin n) :
    ⟪Exceptional.combine a l,w k⟫ = l k * r := by
  rw [Exceptional.combine,sum_inner]
  simp [real_inner_smul_left,h.pair]

lemma Frame.row_point (h : Frame r a w) (l : Row n) (e : Position n) :
    ⟪combine a l,e.point w⟫ = r * (e.height l : ℝ) / e.N := by
  simp only [Position.point,Position.height,real_inner_smul_right,inner_add_right,
    h.combination,Int.cast_add,Int.cast_mul]
  ring

lemma Frame.row_direction (h : Frame r a w) (l : Row n) (e : Position n) :
    ⟪combine a l,e.direction w⟫ = r * (e.change l : ℝ) := by
  simp only [Position.direction,Position.change,real_inner_smul_right,inner_sub_right,
    h.combination,Int.cast_sub,Int.cast_mul]
  ring

lemma Frame.integral (h : Frame r a w) (p : Central r a L Q)
    (l : Row n) (hx : x ∈ Q) : ∃ b : ℤ, ⟪combine a l,x⟫ = b*r := by
  choose b hb using p.integer x (p.sub hx)
  refine ⟨∑ i,l i*b i,?_⟩
  rw [combine,sum_inner,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,h.value,hb,Int.cast_mul]
  ring
end
end PolarHeat.Exceptional
