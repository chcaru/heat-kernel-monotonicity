/-
Interpret checked polynomial rows as the complete finite part of the analytic series.
-/
import ClassicalGroups.ShellList

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets
open Lattice (Fiber)

namespace Plan
variable {p : Plan} {h : ℕ} {cs : Rows}

theorem checked_sum (hp : p.accepts = true) (hb : p.budget h = true)
    (hc : ∀ j < p.samples, (p.trial j).correct = true)
    (hr : r%2 = 1)
    (ht : ∀ j < p.samples, (p.trial j).inspect ((p.trial j).value h) r cs = true)
    (T : ℝ) : p.R < r+2*cs.length ∧
      (CentralCheck.weight p.m h:ℝ)* ∑ v ∈ shells p.m r cs.length, part p.m h T v =
        exp (-T*(r-1))*stack T cs := by
  induction cs generalizing r with
  | nil =>
    have hh := ht 0 (budget_ok hb).1
    simp only [inspect,decide_eq_true_eq] at hh
    simp [shells_zero,stack,show p.R < r from hh]
  | cons c cs ih =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hl : r ≤ p.R := (ht 0 (budget_ok hb).1).1.1
    have hw := polynomial_row hp hb hl hr hc (fun j hj => (ht j hj).1.2) T
    obtain ⟨hu,he⟩ := ih (r:=r+2) (by omega) (fun j hj => (ht j hj).2)
    rw [List.length_cons,shells_succ,sum_union (shells_disjoint _ _ _),
      part_sum _ _ _ (hl.trans (cap31 hp)),mul_add (↑(CentralCheck.weight p.m h):ℝ),he,mul_left_comm,hw,stack,
      Nat.cast_add,Nat.cast_ofNat,show -T*((r:ℝ)+2-1) = -T*(r-1)+ -2*T by ring,exp_add]
    exact ⟨by omega,by ring⟩

theorem truncation (hp : p.represents h cs) (T : ℝ) :
    p.R < 1+2*cs.length ∧
      (CentralCheck.weight p.m h:ℝ)* ∑ v ∈ shells p.m 1 cs.length, part p.m h T v =
        stack T cs := by
  simpa using checked_sum hp.1 hp.2.1 hp.2.2.1 (r:=1) rfl hp.2.2.2 T

theorem omitted (hp : p.represents h cs) (v : Fiber (p.m+1) 1)
    (hv : v ∉ shells p.m 1 cs.length) : (p.R:ℝ)+1 ≤ cost v.val := by
  have ho := parity v.val
  rw [v.property,Int.ModEq] at ho
  have h0 : 0 ≤ energy v.val := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← real_energy]
  suffices (p.R:ℤ)+1 ≤ energy v.val by exact_mod_cast this
  have hl := (truncation hp 0).1
  by_contra! h
  apply hv
  apply mem_biUnion.mpr
  refine ⟨(energy v.val).toNat / 2,mem_range.mpr (by omega),?_⟩
  rw [in_shell (by have := cap31 hp.1;omega)]
  omega

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
