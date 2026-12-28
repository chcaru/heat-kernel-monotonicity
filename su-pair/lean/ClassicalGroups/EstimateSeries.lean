/-
Real restriction and first two derivatives of the truncation error.
-/
import ClassicalGroups.CheckedJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Lattice (Fiber)
open EdgeJets (amp piece total)

def estimate (m h : ℕ) (cs : Rows) (T : ℝ) := (-1:ℝ)^m*stack T cs / weight m h
def err (m h : ℕ) (cs : Rows) := restrictR (tail m h cs.length)

theorem signed_real (m h : ℕ) (v : Fiber (m+1) 1) (T : ℝ) :
    signed m h v T = ↑((-1:ℝ)^m * part m h T v) := by
  simp [signed,extended,part,det_real]

theorem sum_real (m h : ℕ) (T : ℝ) : (∑' v, signed m h v T) = ↑(amp m T h) := by
  simp only [signed_real,amp,total,← tsum_mul_left,Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [part,piece,show -T*(cost v.val-1) = T + -T*cost v.val by ring,exp_add,Nat.add_comm m h]
  congr 1
  ring

variable {p : Plan} {h : ℕ} {cs : Rows}

theorem amp_eq (hp : p.represents h cs) (T : ℝ) :
    amp p.m T h = estimate p.m h cs T + err p.m h cs T := by
  have hw : (weight p.m h:ℝ) ≠ 0 := by exact_mod_cast (weight_pos (Plan.budget_ok hp.2.1).2.1).ne'
  have ha := (Plan.truncation hp T).2
  have hb : ∑ v ∈ shells p.m 1 cs.length, signed p.m h v T = ↑(estimate p.m h cs T) := by
    simp only [signed_real,← Complex.ofReal_sum,← mul_sum,estimate,← ha]
    field_simp
  rw [err,restrictR,tail,sum_real,hb,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  ring

theorem err_bound (hp : p.represents h cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) :
    |err p.m h cs T| ≤ remSize p.dimension T ∧
    HasDerivAt (err p.m h cs) (deriv (err p.m h cs) T) T ∧
    HasDerivAt (deriv (err p.m h cs)) (deriv (deriv (err p.m h cs)) T) T ∧
    |deriv (err p.m h cs) T| ≤ 64*remSize p.dimension T ∧
    |deriv (deriv (err p.m h cs)) T| ≤ 8192*remSize p.dimension T := by
  have he := tail_bound hp hu ht
  exact ⟨(Complex.abs_re_le_norm _).trans (he.2 _ (Metric.mem_ball_self (by positivity))),
    jets_on_disk he⟩
end
end HeatKernel.FirstFoot.CentralCheck
