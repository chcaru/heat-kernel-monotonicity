/-
Full equality of the lifted and downstairs Hessian forms at each point over minus the identity.
-/
import SpinCover.SpinEqualJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem HasField.shifted {v : Space n} (h : HasField f X v) (z : GroupEl n) :
    HasField (shift z f) X (shift z v) := by
  intro g s
  simp only [shift_eval,← mul_assoc]
  exact h (z*g) s

theorem first_average {q : Space n} (hf : Twice f) (hq : Twice q)
    (hh : f + shift z f = (2:ℝ) • q) (X : Tangent n) :
    field X f + shift z (field X f) = (2:ℝ) • field X q := by
  have h := (hf X).1.add ((hf X).1.shifted z)
  rw [hh] at h
  exact h.unique ((hq X).1.smul 2)

theorem mixed_average {q : Space n} (hf : Twice f) (hq : Twice q)
    (hh : f + shift z f = (2:ℝ) • q) (X Y : Tangent n) :
    field X (field Y f) + shift z (field X (field Y f)) = (2:ℝ) • field X (field Y q) := by
  have h := ((hf Y).2 X).add (((hf Y).2 X).shifted z)
  rw [first_average hf hq hh Y] at h
  exact h.unique (((hq Y).2 X).smul 2)

namespace Fundamental

theorem hessian (p : Fundamental a u) (hn : 6 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) (X Y : Tangent n) :
    field X (field Y (u t)) g =
      along X.property (along Y.property ((SO (by omega : 2 ≤ n)).heat t 1)) (cover g) := by
  have h₂ : 2 ≤ n := by omega
  obtain ⟨z,hz⟩ := has_deck (show 0 < n by omega)
  have hh := DFunLike.congr_fun (mixed_average (p.regular t ht)
    ((down_sol h₂ a 1).regular t ht) (p.fiber h₂ he hz ht) X Y) g
  rw [ContinuousMap.add_apply,shift_eval,← p.equal_mixed hn he hz ht hg X Y,
    ContinuousMap.smul_apply,smul_eq_mul,← two_mul,downstairs,map_one] at hh
  have hk : Regular 2 ((SO h₂).heat t 1) := (SO h₂).heat_regular ht 1
  have hd := Regular.step (k:=1) hk Y.property
  erw [(pull_first (hk.lower (by norm_num)) Y).eq,(pull_first hd X).eq,
    pull_eval (Regular.step (k:=0) hd X.property).cont] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

theorem positive_definite (p : Fundamental a u) (hn : 6 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) (X : Tangent n) (hx : X ≠ 0) :
    0 < field X (field X (u t)) g := by
  rw [p.hessian hn he ht hg]
  exact (SO (by omega : 2 ≤ n)).bottom_hessian hg ht X.property (fun h => hx (Subtype.ext h))

end Fundamental
end
end HeatKernel.Spin
