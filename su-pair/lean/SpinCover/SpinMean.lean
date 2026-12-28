/-
The source of the pulled back orthogonal heat kernel is the mean on the two-point fiber.
-/
import SpinCover.SpinPullback

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def avg (z g : GroupEl n) (f : Space n) := (f g + f (z*g)) / 2

theorem avg_descent (hn : 0 < n) (he : Even n) (hz : Deck z) (f : Space n) :
    ∃ F : Base n → ℝ, Continuous F ∧ ∀ g, F (cover g) = avg z g f := by
  let F (y : Base n) := avg z (Function.surjInv (cover_onto hn) y) f
  have hh (g : GroupEl n) : F (cover g) = avg z g f := by
    unfold F
    rcases (sheets he hz _ g).mp (Function.surjInv_eq (cover_onto hn) (cover g)) with h|h
    · rw [h]
    rw [h,avg,avg,← mul_assoc,hz.square,one_mul,add_comm]
  refine ⟨F,(quotient hn).continuous_iff.mpr ?_,hh⟩
  simp only [Function.comp_def,hh,avg]
  exact (f.continuous.add (f.continuous.comp (continuous_const.mul continuous_id))).div_const _

theorem pair_average (hz : Deck z) (f : Space n) {F : Base n → ℝ} (hF : Continuous F) :
    pairing (pullBase F) f = ∫ g, F (cover g) * avg z g f ∂haar n := by
  let H (g : GroupEl n) := F (cover g) * f g
  have h : Continuous H := (hF.comp cover_cont).mul f.continuous
  have he (g : GroupEl n) : F (cover g) * avg z g f = (H g + H (z*g)) / 2 := by
    simp only [H,avg,map_mul,hz.1,one_mul]
    ring
  simp only [he,pairing_eq,pull_eval hF]
  rw [integral_div,integral_add (integrable h)
    (integrable (show Continuous (fun g => H (z*g)) from h.comp (continuous_const.mul continuous_id))),integral_mul_left_eq_self]
  change _ = ((∫ g, H g ∂haar n) + (∫ g, H g ∂haar n)) / 2
  rw [← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem pull_starts (hn : 0 < n) (he : Even n) (hz : Deck z) {K : ℝ → Base n → ℝ}
    (p : Polar.Kernel a.identity (cover x) K) :
    Starts (fun t => pullBase (K t)) (avg z x) := by
  intro f
  obtain ⟨F,hF,hg⟩ := avg_descent hn he hz f
  rw [← hg]
  refine (p.source F hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hk := (p.regular t ht).cont
  rw [pair_average hz f hk,← push_apply hn (hk.fun_mul hF)]
  simp only [hg]

def downstairs (hn : 2 ≤ n) (x : GroupEl n) (t : ℝ) :=
  pullBase ((SO hn).heat t (cover x))

theorem down_sol (hn : 2 ≤ n) (a : Frame n) (x : GroupEl n) :
    Solution a (downstairs hn x) :=
  pull_solution ((SO hn).fundamental a.identity (cover x))

theorem down_source (hn : 2 ≤ n) (he : Even n) (hz : Deck z) (x : GroupEl n) :
    Starts (downstairs hn x) (avg z x) := by
  obtain ⟨a⟩ := frame_exists n
  exact pull_starts (a:=a) (by omega) he hz ((SO hn).fundamental a.identity (cover x))

theorem down_eval (hn : 2 ≤ n) (ht : 0 < t) (x g : GroupEl n) :
    downstairs hn x t g = (SO hn).heat t (cover x) (cover g) :=
  pull_eval ((SO hn).heat_regular ht (cover x)).cont _
end
end HeatKernel.Spin
