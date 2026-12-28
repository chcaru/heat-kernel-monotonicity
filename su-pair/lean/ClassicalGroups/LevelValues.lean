/-
Compactly supported smooth interpolation of prescribed velocities at finitely many real levels.
-/
import ClassicalGroups.UniformInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set



theorem interpolate {T : Set ℝ} (hT : T.Finite) (a : ℝ → ℝ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ ∀ x ∈ T, c x = a x := by
  induction T,hT using Set.Finite.induction_on with
  | empty => exact ⟨0,contDiff_const,.zero,by simp⟩
  | @insert x T hx hT ih =>
    obtain ⟨f,hf,hc,he⟩ := ih
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hT.isClosed.isOpen_compl x hx
    let u : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    have hu : ContDiff ℝ ∞ ⇑u := u.contDiff
    refine ⟨f + (fun _ => a x - f x) * ⇑u,hf.add (contDiff_const.mul hu),
      hc.add u.hasCompactSupport.mul_left,?_⟩
    intro y hy
    simp only [Pi.add_apply,Pi.mul_apply]
    rcases mem_insert_iff.mp hy with rfl|h
    · rw [u.one_of_mem_closedBall (Metric.mem_closedBall_self u.rIn_pos.le)]
      ring
    · have hv : u.rOut ≤ dist y x := le_of_not_gt fun h' => hs h' h
      rw [u.zero_of_le_dist hv,mul_zero,add_zero,he y h]

theorem level_speed {X : Type} {C : Set X} {f d : X → ℝ}
    (h : (f '' C).Finite) (he : ∀ x ∈ C, ∀ y ∈ C, f x = f y → d x = d y) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ ∀ x ∈ C, c (f x) = d x := by
  classical
  let a (t : ℝ) := if h : t ∈ f '' C then d h.choose else 0
  obtain ⟨c,hc,hs,hc'⟩ := interpolate h a
  refine ⟨c,hc,hs,fun x hx => ?_⟩
  have ht : f x ∈ f '' C := ⟨x,hx,rfl⟩
  rw [hc' _ ht,show a (f x) = _ from dif_pos ht]
  exact he _ ht.choose_spec.1 _ hx ht.choose_spec.2
end
end HeatKernel.ClassicalGroups.Matching
