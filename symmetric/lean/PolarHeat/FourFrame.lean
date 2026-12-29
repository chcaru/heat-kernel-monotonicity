/-
The scaled D₄ lattice with its F₄ ordered frame. No choice of length unit is imposed.
-/
import PolarHeat.HexOrder
import PolarHeat.Checkerboard
import PolarHeat.RowOrder

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


def midpoint (u v w z : V) := (1/2:ℝ) • (u + v + w + z)
def lattice (u v w z : V) := Submodule.span ℤ ({midpoint u v w z,v,w,z} : Set V)
def axes (u v w z : V) : Fin (3+1) → V := ![u, v+w+z, v+w - (2:ℝ) • z, v-w]

structure Quad (r : ℝ) (u v w z : V) : Prop where
  pos : 0 < r
  hu : ‖u‖ ^ 2 = r
  hv : ‖v‖ ^ 2 = r
  hw : ‖w‖ ^ 2 = r
  hz : ‖z‖ ^ 2 = r
  uv : ⟪u,v⟫ = 0
  uw : ⟪u,w⟫ = 0
  uz : ⟪u,z⟫ = 0
  vw : ⟪v,w⟫ = 0
  vz : ⟪v,z⟫ = 0
  wz : ⟪w,z⟫ = 0

lemma axes_eq (u v w z : V) : Claw.axes (midpoint u v w z) v w z = axes u v w z := by
  unfold Claw.axes axes
  rw [show (2:ℝ) • midpoint u v w z - (v+w+z) = u by unfold midpoint; module]

namespace Quad
variable (h : Quad r u v w z)
include h

lemma claw : Claw (r/2) (midpoint u v w z) v w z := by
  refine ⟨half_pos h.pos,?_,by rw [h.hv]; ring,by rw [h.hw]; ring,
    by rw [h.hz]; ring,?_,?_,?_,h.vw,h.vz,h.wz⟩
  · simp only [midpoint,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,
      norm_add_sq_real,inner_add_left,h.hu,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz]
    ring
  all_goals
    simp [midpoint,real_inner_smul_left,inner_add_left,real_inner_comm v w,real_inner_comm v z,
      real_inner_comm w z,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz]
    ring

lemma frame : Frame (axes u v w z) := by
  rw [← axes_eq]
  exact h.claw.frame

lemma chamber [FiniteDimensional ℝ V] :
    ∃ E : Chamber (lattice u v w z), E.F = panels (axes u v w z) := by
  refine ⟨h.claw.chamber,?_⟩
  rw [← axes_eq]
  rfl

lemma coordinates (hx : InteriorPoint (panels (axes u v w z)) x) :
    ⟪rescale r u,x⟫ < 1/2 ∧
    ⟪rescale r v,x⟫ + ⟪rescale r w,x⟫ + ⟪rescale r z,x⟫ < ⟪rescale r u,x⟫ ∧
    ⟪rescale r w,x⟫ < ⟪rescale r v,x⟫ ∧ ⟪rescale r z,x⟫ < ⟪rescale r w,x⟫ ∧
    0 < ⟪rescale r z,x⟫ := by
  have h' := hx
  simp [InteriorPoint,panels,Mirror.cut,axes,h.hu,inner_sub_left] at h'
  have h0 := h'.2.2 0
  have h1 := h'.2.2 1
  have h2 := h'.2.2 2
  change ⟪v+w+z,x⟫ < ⟪u,x⟫ at h0
  change ⟪v+w-(2:ℝ) • z,x⟫ < ⟪v+w+z,x⟫ at h1
  change ⟪v-w,x⟫ < ⟪v+w-(2:ℝ) • z,x⟫ at h2
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at h0 h1 h2
  have hr := h.pos
  simp only [rescale,real_inner_smul_left]
  field_simp
  refine ⟨?_,?_,h'.2.1,?_,?_⟩ <;> linarith [h'.1]

end Quad
end
end PolarHeat.PDE.Four
