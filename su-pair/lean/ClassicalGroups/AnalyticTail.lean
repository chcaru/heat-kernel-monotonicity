/-
Uniform summation and the holomorphic error on a relative disk.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import ClassicalGroups.RealWindow

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem atom_diff {j : ℤ} (v : Fiber n j) : Differentiable ℂ (atom v) := by
  unfold atom
  simp only [Matrix.det_apply',jets,Matrix.of_apply,B]
  fun_prop

def AnalyticBound (f : ℂ → ℂ) (a : ℂ) (r M : ℝ) :=
  DifferentiableOn ℂ f (Metric.ball a r) ∧ ∀ x ∈ Metric.ball a r, ‖f x‖ ≤ M

theorem remainder {ι : Type*} (A : ι → ℂ → ℂ) (s : Finset ι) (e : ι → (Fin n → ℤ))
    (he : Function.Injective e) (w : Window n T) {a : ℂ} {r : ℝ}
    (hd : ∀ i, Differentiable ℂ (A i))
    (h : ∀ i, i ∉ s → ∀ x ∈ Metric.ball a r, ‖A i x‖ ≤ exp (-T/2) * exp (-cost (e i))) :
    AnalyticBound (fun x => (∑' i, A i x) - ∑ i ∈ s, A i x) a r (exp (-T/4)) := by
  let κ := ↑(s : Set ι)ᶜ
  let g := fun i : κ => e i.val
  have hg : Function.Injective g := he.comp Subtype.val_injective
  have hu := (gauss n).mul_left (exp (-T/2))
  have hs := hu.summable.comp_injective hg
  have hb (x : ℂ) (hx : x ∈ Metric.ball a r) := fun i : κ =>
    h i.val (show i.val ∉ s from i.property) x hx
  have hm (x : ℂ) (hx : x ∈ Metric.ball a r) :=
    Summable.of_norm_bounded (f := fun i : κ => A i.val x) hs (hb x hx)
  have heq : Set.EqOn (fun x => (∑' i, A i x) - ∑ i ∈ s, A i x)
      (fun x => ∑' i : κ, A i.val x) (Metric.ball a r) := by
    intro x hx
    have ha := HasSum.add_compl (s.hasSum (fun i => A i x)) (hm x hx).hasSum
    simp only [ha.tsum_eq,add_sub_cancel_left]
  constructor
  · refine (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i : κ => A i.val) hs (fun i => (hd _).differentiableOn)
      Metric.isOpen_ball (fun i x hx => hb x hx i)).congr heq
  intro x hx
  rw [heq hx]
  refine (norm_tsum_le_tsum_norm (hm x hx).norm).trans ?_
  exact ((hm x hx).norm.tsum_le_tsum_of_inj g hg (fun _ _ => by positivity)
    (hb x hx) hu.summable).trans (hu.tsum_eq.trans_le w.mass)


theorem tail_zero (w : Window n T) :
    AnalyticBound (fun z => Z n 0 z - 1) T (T/4) (exp (-T/4)) := by
  have h := remainder atom {vacuum n} Subtype.val Subtype.val_injective w
    (a := (T:ℂ)) (r := T/4) atom_diff
    (fun v hv _ hz => atom_bound (by norm_num) v
      (le_of_not_gt fun he => hv (mem_singleton.mpr (short_zero v he))) w
      (Metric.ball_subset_closedBall hz))
  simpa [Z,wave,vacuum_atom] using h

theorem tail_one (w : Window n T) :
    AnalyticBound (fun z => (∑' v : Fiber n 1, atom v z) - laguerre n z)
      T (T/4) (exp (-T/4)) := by
  have h := remainder atom (univ.map ⟨unitLift,inj_lift⟩) Subtype.val Subtype.val_injective w
    (a := (T:ℂ)) (r := T/4) atom_diff
    (fun v hv _ hz => atom_bound (by norm_num) v
      (le_of_not_gt fun he => hv (by
        obtain ⟨i,hi⟩ := short_one v he
        exact mem_map.mpr ⟨i,mem_univ _,hi.symm⟩)) w (Metric.ball_subset_closedBall hz))
  simp only [sum_map,Function.Embedding.coeFn_mk,ground] at h
  exact h
end
end HeatKernel.FirstFoot.ShortTime
