/-
The minimal and non-minimal lifts in the two central sectors.
-/
import ClassicalGroups.JetLevel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


variable {j : ℤ}

def vacuum (n : ℕ) : Fiber n 0 := ⟨0,by simp⟩
def unitLift (i : Fin n) : Fiber n 1 := ⟨Winding.single i 1,Winding.single_sum i 1⟩

theorem inj_lift : Function.Injective (unitLift (n := n)) := by
  intro i k h
  by_contra ne
  have e := congrFun (congrArg Subtype.val h) i
  simp [unitLift,Winding.single,ne] at e

theorem priced (i : Fin n) : cost (unitLift i).val = 1 := by
  simp [cost,unitLift,Winding.single,apply_ite,ite_pow]

theorem outside (v : Fiber n j) (h : cost v.val - j < 2) (i : Fin n) :
    v.val i = 0 ∨ v.val i = 1 := by
  have hk (a : ℤ) : a = 0 ∨ a = 1 ∨ 2 ≤ (a:ℝ)^2-a := by
    suffices a = 0 ∨ a = 1 ∨ 2 ≤ a^2-a by exact_mod_cast this
    rcases (show a=0 ∨ a=1 ∨ 2 ≤ a ∨ a ≤ -1 by omega) with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · right;right;nlinarith
    · right;right;nlinarith
  have he : cost v.val - j = ∑ k, ((v.val k:ℝ)^2 - v.val k) := by
    rw [sum_sub_distrib,← Int.cast_sum,v.property,cost]
  rw [he] at h
  have hh : (v.val i:ℝ)^2 - v.val i < 2 := by
    refine lt_of_le_of_lt (single_le_sum (f := fun k => (v.val k:ℝ)^2 - v.val k) ?_ (mem_univ i)) h
    intro a _
    rcases hk (v.val a) with e|e|e
    · simp [e]
    · simp [e]
    linarith
  exact (hk (v.val i)).imp_right fun h' => h'.resolve_right (not_le.mpr hh)

theorem short_zero (v : Fiber n 0) (h : cost v.val - (↑(0:ℤ):ℝ) < 2) : v = vacuum n := by
  have e := outside v h
  apply Subtype.ext
  funext i
  have ha := single_le_sum (f := v.val) (fun a _ => (show 0 ≤ v.val a by specialize e a;omega))
    (mem_univ i)
  rw [v.property] at ha
  change v.val i = 0
  specialize e i;omega

theorem short_one (v : Fiber n 1) (h : cost v.val - (↑(1:ℤ):ℝ) < 2) : ∃ i, v = unitLift i := by
  have e := outside v h
  obtain ⟨i,hi⟩ : ∃ i, v.val i = 1 := by
    by_contra! nh
    have h0 := sum_eq_zero (s := univ) (f := v.val) fun i _ => (e i).resolve_right (nh i)
    rw [v.property] at h0;contradiction
  refine ⟨i,Subtype.ext (funext fun k => ?_)⟩
  change v.val k = if k = i then 1 else 0
  split
  · subst k;exact hi
  next hki =>
    have ha := single_le_sum (f := v.val) (fun a _ => (show 0 ≤ v.val a by specialize e a;omega))
      (mem_erase.mpr ⟨hki,mem_univ k⟩)
    have hb := sum_erase_add univ v.val (mem_univ i)
    rw [v.property,hi] at hb
    specialize e k;omega
end
end HeatKernel.FirstFoot.ShortTime
