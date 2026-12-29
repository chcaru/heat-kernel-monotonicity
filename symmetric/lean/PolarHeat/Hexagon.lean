/-
The two root lengths on a scaled triangular lattice, in unnormalized orthogonal coordinates.
-/
import PolarHeat.CubeMixed
import PolarHeat.Triangle

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v x A B : V} {w : Mirror V} {ι : Type} [Fintype ι] {R : ι → Factor V}


def hex (u v : V) := Submodule.span ℤ ({u,(1/2:ℝ) • (u+v)} : Set V)

def shortHex (A B : V) (g : V → ℝ) := g ((2:ℝ) • B) + pair g A B

def longHex (A B : V) (g : V → ℝ) := g ((2:ℝ) • A) + pair g A ((3:ℝ) • B)

def HexList (R : ι → Factor V) (A B : V) := ∃ s l : ℝ, 0 ≤ s ∧ 0 ≤ l ∧
  ∀ g : V → ℝ, Function.Even g → mass R g = s * shortHex A B g + l * longHex A B g

structure HexFrame (r : ℝ) (u v : V) : Prop where
  pos : 0 < r
  first : ‖u‖ ^ 2 = r
  last : ‖v‖ ^ 2 = 3*r
  ortho : ⟪u,v⟫ = 0

namespace HexFrame

variable (h : HexFrame r u v)
include h

lemma frame : Frame ![u,v] := by
  have hr := h.pos
  constructor
  · intro i
    fin_cases i <;> simp [h.first,h.last] <;> positivity
  intro i j e
  fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim |
    simp [h.ortho,real_inner_comm u v]

lemma chamber [FiniteDimensional ℝ V] :
    ∃ D : Chamber (hex u v), D.F = panels ![u,v] := by
  let y := (1/2:ℝ) • (u+v)
  have hu : ‖u‖ ^ 2 = 2 * (r/2) := by rw [h.first]; ring
  have hy : ‖y‖ ^ 2 = 2 * (r/2) := by
    rw [show y = _ from rfl,norm_smul,mul_pow,norm_add_sq_real,h.first,h.last,h.ortho,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hv : ⟪u,y⟫ = r/2 := by
    rw [show y = _ from rfl,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,h.first,h.ortho]
    ring
  refine ⟨triangleChamber _ _ _ (half_pos h.pos) hu hy hv,?_⟩
  change panels ![u,(2:ℝ) • y - u] = _
  rw [show (2:ℝ) • y - u = v by unfold y; module]

lemma dual :
    ⟪rescale r u,u⟫ = 1 ∧ ⟪rescale r u,v⟫ = 0 ∧
    ⟪rescale (3*r) v,u⟫ = 0 ∧ ⟪rescale (3*r) v,v⟫ = 1 := by
  have hr := h.pos
  simp [rescale,real_inner_smul_left,real_inner_comm u v,h.first,h.last,h.ortho,hr.ne']
  field_simp

lemma coords (hx : InteriorPoint (panels ![u,v]) x) :
    0 < ⟪rescale (3*r) v,x⟫ ∧ 3 * ⟪rescale (3*r) v,x⟫ < ⟪rescale r u,x⟫ ∧
      ⟪rescale r u,x⟫ < 1/2 := by
  simp [InteriorPoint,panels,Mirror.cut,inner_sub_left,h.first] at hx
  have hr := h.pos
  simp only [rescale,real_inner_smul_left]
  field_simp
  constructor
  · linarith [hx.2.1]
  constructor <;> linarith [hx.2.2,hx.1]

end HexFrame
end
end PolarHeat.PDE
