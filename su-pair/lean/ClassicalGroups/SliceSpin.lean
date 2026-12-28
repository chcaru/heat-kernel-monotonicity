/-
Real evaluation, column reversal and the finite charge-one shell.
-/
import ClassicalGroups.FirstAddress

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets
open Lattice (Fiber)

theorem determinant_eq {h : ℕ} (hh : m+h ≤ 16) (v : Spin m) (T : ℝ) :
    (jetEval T v h).det = weight m h * (jet (unpack v) (m+h) T).det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (jetEval T v h),← weight_eq,
    Nat.cast_prod,← Equiv.prod_comp Fin.revPerm (fun j : Fin (m+1) => (den (height h j):ℝ)),
    ← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  simp only [Matrix.submatrix_apply,jetEval,Matrix.of_apply,jet,unpack,Function.comp_apply,
    index_rev,Fin.revPerm_apply]
  rw [slot_real ((height_le _).trans hh),step_eq]

theorem unpack_inj : Function.Injective (@unpack m) := by
  intro v u h
  funext i
  have e := congrFun h i.rev
  simp [unpack,site,Plan.shift] at e
  exact Fin.ext e

theorem exists_spin (v : Fin (m+1) → ℤ) (hv : energy v ≤ 31) : ∃ w : Spin m, unpack w = v := by
  have hh (i : Fin (m+1)) : -5 ≤ v i ∧ v i ≤ 5 := by
    have hl := (single_le_sum (s:=univ) (f:=fun j => (v j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hv
    constructor <;> by_contra! he <;> nlinarith
  let w : Spin m := fun i => ⟨(v i.rev + 5).toNat,by have := hh i.rev;omega⟩
  refine ⟨w,?_⟩
  ext i
  simp only [unpack,Function.comp_apply,Fin.revPerm_apply,site,w,Plan.shift,Fin.rev_rev]
  have := hh i;omega

def shell (m r : ℕ) : Finset (Fiber (m+1) 1) :=
  ((univ.filter (fun v : Spin m => energy (unpack v) = r ∧ ∑ i, unpack v i = 1)).attach).image
    (fun v => ⟨unpack v.val,(mem_filter.mp v.property).2.2⟩)

theorem in_shell (hr : r ≤ 31) (v : Fiber (m+1) 1) :
    v ∈ shell m r ↔ energy v.val = r := by
  rw [shell,mem_image]
  constructor
  · rintro ⟨w,_,rfl⟩
    exact (mem_filter.mp w.property).2.1
  intro he
  obtain ⟨w,hw⟩ := exists_spin v.val (by omega)
  exact ⟨⟨w,mem_filter.mpr ⟨mem_univ _,by rw [hw];exact ⟨he,v.property⟩⟩⟩,mem_attach _ _,Subtype.ext hw⟩
end
end HeatKernel.FirstFoot.CentralCheck
