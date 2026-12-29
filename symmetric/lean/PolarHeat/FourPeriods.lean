/-
In type F4 the integral upper bound equals the lower lattice.
Apply the two independent length-class tests in that unique form.
-/
import PolarHeat.FourSupport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


namespace FFamily
variable (h : FFamily r s l b R) (p : CentralForm R L)
include h p

lemma upper : L ≤ half b := by
  obtain ⟨ha,_,hd⟩ := h.check p.toSimple (test_upper L) p.upper
  intro z hz
  apply h.half_of
  · intro i
    obtain ⟨k,hk⟩ := hd i z hz
    refine ⟨-k,?_⟩
    simp only [rescale,smul_sub,inner_sub_left] at hk
    rw [Int.cast_neg,← hk,neg_sub]
    rfl
  obtain ⟨k,hk⟩ := ha 0 z hz
  exact ⟨k,(real_inner_smul_left ..).symm.trans hk⟩

lemma lower : half b ≤ L := by
  obtain ⟨ha,hb,_⟩ := h.check p.toSimple (test_span L) (coroot_le.mp p.lower)
  have hq : ‖b 0 + b 1 + b 2 + b 3‖^2 = 4*r := by
    have e := h.quad
    simp only [norm_add_sq_real,inner_add_left,h.size,e.uv,e.uw,e.uz,e.vw,e.vz,e.wz]
    ring
  rw [dual_grid]
  simp only [dual_double h.positive (h.size _)] at ha
  simp only [dual_scaled h.positive (by norm_num : (0:ℝ)<4) hq,show (2/4:ℝ) = 1/2 by norm_num] at hb
  apply Submodule.span_le.mpr
  rintro _ (rfl|rfl|rfl|hx)
  · exact hb
  · exact ha 1
  · exact ha 2
  rw [Set.mem_singleton_iff.mp hx]
  exact ha 3

theorem positive_form : PositiveForm R L := by
  rw [le_antisymm (h.upper p) (h.lower p),dual_grid]
  exact PositiveForm.four _ _ _ _ r h.quad h.axes_span ⟨s,l,h.short.le,h.long.le,h.rows⟩

end FFamily
end
end PolarHeat.ClassicalType
