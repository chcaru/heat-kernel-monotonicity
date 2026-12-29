/-
Reflection of both signed length orbits in each face of the triangular chamber.
-/
import PolarHeat.Hexagon

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v x A B : V} {w : Mirror V} {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma HexList.fixed (h : HexList R A B) {T : V ≃ₗᵢ[ℝ] V}
    (hs : (T A = A ∨ T A = -A) ∧ (T B = B ∨ T B = -B) ∨
      T A = (1/2:ℝ) • (A + (3:ℝ) • B) ∧ T B = (1/2:ℝ) • (A-B)) :
    InvariantMass R T := by
  obtain ⟨s,l,-,-,he⟩ := h
  intro g hg
  rw [he _ (even_comp hg T),he _ hg]
  simp only [shortHex,longHex,pair,Function.comp_apply,map_smul,map_add,map_sub]
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hp := pair_sign hg ha hb
    have hb' : (3:ℝ) • T B = (3:ℝ) • B ∨ (3:ℝ) • T B = -((3:ℝ) • B) := by
      rcases hb with e|e <;> simp [e]
    have hq := pair_sign hg ha hb'
    unfold pair at hp hq
    rw [hp,hq]
    rcases ha with e|e <;> rcases hb with d|d <;> simp [e,d,hg _]
  rw [show (2:ℝ) • T B = A-B by rw [hb]; module,
      show T A - T B = (2:ℝ) • B by rw [ha,hb]; module,
      show T A + T B = A+B by rw [ha,hb]; module,
      show (2:ℝ) • T A = A + (3:ℝ) • B by rw [ha]; module,
      show T A - (3:ℝ) • T B = -(A - (3:ℝ) • B) by rw [ha,hb]; module,
      show T A + (3:ℝ) • T B = (2:ℝ) • A by rw [ha,hb]; module,hg]
  ring

lemma HexFrame.invariant (h : HexFrame r u v)
    (hr : HexList R (rescale r u) (rescale (3*r) v)) (hw : w ∈ panels ![u,v]) :
    InvariantMass R w.linear := by
  apply hr.fixed
  rcases hw with rfl|rfl|⟨i,rfl⟩
  · left
    simp only [rescale,map_smul]
    have he : (Mirror.mk (-u) (-1)).linear u = -u :=
      mirror_neg (c := -1) (by norm_num) (by simp)
    have h' : (Mirror.mk (-u) (-1)).linear v = v := mirror_fixes (by simp [h.ortho])
    simp [he,h']
  · left
    have he : (Mirror.mk v 0).linear v = -v := mirror_neg one_ne_zero (by simp)
    have h' : (Mirror.mk v 0).linear u = u := mirror_fixes (by simp [real_inner_comm u v,h.ortho])
    simp [rescale,he,h']
  right
  fin_cases i
  have hp := h.pos
  let w : Mirror V := ⟨u-v,0⟩
  have hu : w.linear u = u - (1/2:ℝ) • (u-v) := by
    rw [Mirror.linear_eq]
    change u - (2 * ⟪u-v,u⟫ / ‖u-v‖^2) • (u-v) = _
    rw [norm_sub_sq_real,inner_sub_left,real_inner_comm u v,real_inner_self_eq_norm_sq,
      h.first,h.last,h.ortho]
    congr 2
    ring_nf
    simp [hp.ne']
  have hv : w.linear v = v - (-3/2:ℝ) • (u-v) := by
    rw [Mirror.linear_eq]
    change v - (2 * ⟪u-v,v⟫ / ‖u-v‖^2) • (u-v) = _
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,h.first,h.last,h.ortho]
    congr 2
    ring_nf
    simp [hp.ne']
  change w.linear (rescale r u) = _ ∧ w.linear (rescale (3*r) v) = _
  simp only [rescale,map_smul,hu,hv,mul_inv_rev]
  constructor <;> module
end
end PolarHeat.PDE
