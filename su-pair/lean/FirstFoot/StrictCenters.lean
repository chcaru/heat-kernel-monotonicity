/-
Control the acceleration of the difference between an upper and a lower
reflected center. The bound depends only on a uniform separation and the
labels. It does not require upper bounds on the individual velocities.
-/
import FirstFoot.ForceControl
import FirstFoot.NoContact

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def CenterRange (X : ℤ → ℝ) (a i j : ℤ) : Prop :=
  ∀ k, pairCenter X a j ≤ pairCenter X a k ∧ pairCenter X a k ≤ pairCenter X a i

def centerSpan (X : ℤ → ℝ) (a i j : ℤ) := pairCenter X a i-pairCenter X a j

def controlSum (d : ℝ) (i : ℤ) := Circle.K (d/2) 1 (-(i:ℝ)*d)

variable {n : ℕ} {X F : ℤ → ℝ} {a i j : ℤ} {T d : ℝ}

theorem controlSum_series (hd : 0 < d) (i : ℤ) :
    HasSum (fun k : ℤ => Circle.k 1 (((k:ℝ)-i)*d)) (controlSum d i) := by
  refine (Circle.at_one.sum (half_pos hd) (-(i:ℝ)*d)).congr_fun fun k => ?_
  congr 1
  ring

theorem controlSum_pos (hd : 0 < d) (i : ℤ) : 0 < controlSum d i :=
  Circle.at_one.Kpos (half_pos hd) _

namespace CenterRange

theorem nonneg (h : CenterRange X a i j) : 0 ≤ centerSpan X a i j :=
  sub_nonneg.mpr (h j).2

theorem extreme_lift (h : CenterRange X a i j) (hr : OrderedLift n T X) (hf : ForceLaw X F) :
    pairCenter F a j ≤ 0 ∧ 0 ≤ pairCenter F a i := by
  have h1 := (hf.center a i).nonneg fun k => hr.pull_nonneg (h k).2
  have h2 := (hf.center a j).nonpos fun k => hr.pull_nonpos (h k).1
  constructor <;> linarith only [h1,h2]

theorem strict_lift (h : CenterRange X a i j) (hr : OrderedLift n T X) (hf : ForceLaw X F)
    (hw : 0 < centerSpan X a i j) : 0 < pairCenter F a i := by
  have hne : i ≠ j := by intro he; simp [centerSpan,he] at hw
  have hp : 0 < pull X a i j :=
    response_pos hw ((le_abs_self _).trans_lt (hr.separate a hne))
  have he := hf.center a i
  have hh := he.summable.le_tsum j (fun k _ => hr.pull_nonneg (h k).2)
  rw [he.tsum_eq] at hh
  linarith only [hp,hh]

theorem extreme (h : CenterRange X a i j) (hr : PeriodRow n T X) (hf : ForceLaw X F) :
    pairCenter F a j ≤ 0 ∧ 0 ≤ pairCenter F a i :=
  h.extreme_lift hr.toOrderedLift hf

theorem strict (h : CenterRange X a i j) (hr : PeriodRow n T X) (hf : ForceLaw X F)
    (hw : 0 < centerSpan X a i j) : 0 < pairCenter F a i :=
  h.strict_lift hr.toOrderedLift hf hw

theorem control (h : CenterRange X a i j) (hs : Separated X d) (hd : 0 < d)
    (hf : ForceLaw X F) :
    centerSpan F a i j ≤ responseCoeff d * (controlSum d i+controlSum d j) *
      centerSpan X a i j := by
  let w := centerSpan X a i j
  have h1 := hasSum_le (f := pull X a i)
    (fun k => hs.pull_bound hd (h k).2 (show pairCenter X a i-pairCenter X a k ≤ w from
      sub_le_sub_left (h k).1 _))
    (hf.center a i) ((controlSum_series hd i).mul_left (2*w*responseCoeff d))
  have hl (k : ℤ) : -pull X a j k ≤ 2*w*responseCoeff d * Circle.k 1 (((k:ℝ)-j)*d) := by
    rw [pull_swap,← Circle.k_neg,← neg_mul,neg_sub]
    exact hs.pull_bound hd (h k).1 (sub_le_sub_right (h k).2 _)
  have h2 := hasSum_le hl (hf.center a j).neg
    ((controlSum_series hd j).mul_left (2*w*responseCoeff d))
  change pairCenter F a i-pairCenter F a j ≤ responseCoeff d*(controlSum d i+controlSum d j)*w
  linarith only [h1,h2]

end CenterRange

namespace Trajectory

variable (m : Trajectory n)

/-- Strict separation of the two extreme centers follows from their
terminal data, without real analyticity of the trajectories. -/
theorem strict_centers (hn : 0 < n) (ht : 0 < T)
    (hr : ∀ t, 0 < t → CenterRange (m.X t) a i j)
    (hterm : ∃ t, T ≤ t ∧ 0 < centerSpan (m.X t) a i j) :
    0 < centerSpan (m.X T) a i j := by
  refine no_contact (w := fun t => centerSpan (m.X t) a i j)
    (v := fun t => centerSpan (m.v t) a i j) (f := fun t => centerSpan (m.F t) a i j) ht
    (fun t h => (m.velocity_center a i t h).fun_sub (m.velocity_center a j t h))
    (fun t h => (m.accel_center a i t h).fun_sub (m.accel_center a j t h))
    (fun t h => (hr t h).nonneg) ?_ ?_ hterm
  · intro t h
    obtain ⟨h1,h2⟩ := (hr t h).extreme_lift (m.row t h) (m.law t h)
    exact sub_nonneg.mpr (h1.trans h2)
  · intro b hb
    obtain ⟨d,hd,hs⟩ := m.separated hn ht hb
    refine ⟨responseCoeff d * (controlSum d i+controlSum d j),
      (mul_pos (responseCoeff_pos d) (add_pos (controlSum_pos hd _) (controlSum_pos hd _))).le,?_⟩
    intro t h
    exact (hr t (ht.trans_le h.1)).control (hs t h) hd (m.law t (ht.trans_le h.1))

end Trajectory

namespace Motion

variable {edge : ℕ} (m : Motion n edge)

/-- Strict separation of the two extreme centers follows from their
terminal data, without real analyticity of the trajectories. -/
theorem strict_centers (ht : 0 < T)
    (hr : ∀ t, 0 < t → CenterRange (m.X t) a i j)
    (hterm : ∃ t, T ≤ t ∧ 0 < centerSpan (m.X t) a i j) :
    0 < centerSpan (m.X T) a i j :=
  m.trajectory.strict_centers (by have := m.degree; omega) ht hr hterm

end Motion

end
end HeatKernel.FirstFoot
