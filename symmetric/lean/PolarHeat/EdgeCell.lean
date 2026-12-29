/-
Verify minimization on the full open edge using only two entries of every positive coroot.
-/
import PolarHeat.EdgeCoordinates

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


def signed (a : Fin n → V) (B : List (Row n)) : Set V :=
  {z | ∃ l ∈ B, z = combine a l ∨ z = -combine a l}

structure Roots (r : ℝ) (a : Fin n → V) (B : List (Row n)) (Q : Submodule ℤ V) : Prop where
  system : Crystallographic (signed a B)
  size : ∀ l ∈ B, ‖combine a l‖^2 = 2*r
  coroots : Q = Submodule.span ℤ (signed a B)

lemma Position.Valid.number (h : e.Valid) : 0 < (e.N:ℝ) := by exact_mod_cast h.npos

lemma Position.Valid.face_eq (h : e.Valid) :
    (e.c:ℝ)*e.u+e.b*e.v=e.N := by exact_mod_cast h.face

lemma Position.Valid.weights (h : e.Valid) : ∀ᶠ t in 𝓝 (0:ℝ),
    0 ≤ (e.u:ℝ)/e.N-t*e.b ∧ 0 ≤ (e.v:ℝ)/e.N+t*e.c := by
  have hu : 0 < (e.u:ℝ) := by exact_mod_cast h.upos
  have hv : 0 < (e.v:ℝ) := by exact_mod_cast h.vpos
  have he := h.number
  have hh := (show Continuous (fun t : ℝ => (e.u:ℝ)/e.N-t*e.b) by fun_prop).continuousAt
    (x := 0)
  have hi := (show Continuous (fun t : ℝ => (e.v:ℝ)/e.N+t*e.c) by fun_prop).continuousAt
    (x := 0)
  exact (hh.eventually (le_mem_nhds (by simpa using div_pos hu he))).and
    (hi.eventually (le_mem_nhds (by simpa using div_pos hv he)))

lemma Frame.edge (h : Frame r a w) (hs : Roots r a B Q) (hv : e.Valid)
    (hb : ∀ l ∈ B, e.bounded l) : Edge Q (e.point w) (e.direction w) := by
  filter_upwards [hv.weights] with t ht
  let u := (e.u:ℝ)/e.N-t*e.b
  let v := (e.v:ℝ)/e.N+t*e.c
  have he : u*e.c+v*e.b = 1 := by
    unfold u v
    field_simp [hv.number.ne']
    linarith only [hv.face_eq]
  rw [hs.coroots,hs.system.cell]
  rintro _ ⟨l,hl,hz⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb l hl
  have hu : 0 ≤ u * l e.i := mul_nonneg ht.1 (by exact_mod_cast h₁)
  have hw : 0 ≤ v * l e.j := mul_nonneg ht.2 (by exact_mod_cast h₃)
  have ht' : u*l e.i + v*l e.j ≤ 1 := by
    rw [← he]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) ht.1)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h₄) ht.2)
  have hi : ⟪e.point w+t • e.direction w,combine a l⟫ = r*(u*l e.i + v*l e.j) := by
    rw [real_inner_comm,inner_add_right,real_inner_smul_right,h.row_point,h.row_direction]
    simp only [Position.height,Position.change,u,v,Int.cast_add,Int.cast_sub,Int.cast_mul]
    ring
  rcases hz with rfl|rfl
  · rw [hi,hs.size _ hl]
    linarith only [mul_le_of_le_one_right h.pos.le ht']
  rw [inner_neg_right,hi,norm_neg,hs.size _ hl]
  linarith only [h.pos,mul_nonneg h.pos.le (add_nonneg hu hw)]
end
end PolarHeat.Exceptional
