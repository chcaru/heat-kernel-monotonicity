/-
The actual heat density has a unique and nondegenerate global time maximum for all sufficiently large n.
-/
import ClassicalGroups.EarlySign

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


structure Peak (n : ℕ) (T : ℝ) : Prop where
  big : Large n
  low : (n:ℝ)^2/3 < T
  high : T < (n:ℝ)^2
  zero : score n T = 0

theorem Large.peak (h : Large n) : ∃ T, Peak n T := by
  obtain ⟨T,ha,hb,hc⟩ := h.zero
  exact ⟨T,h,ha,hb,hc⟩

namespace Peak

variable (p : Peak n T)
include p

theorem initial : start n < T := by
  unfold start; nlinarith [p.low]

theorem plateau : Plateau n T := p.big.plateau.mono p.initial.le

theorem pos : 0 < T := p.plateau.pos

theorem time_lt : π^2/T < 3*π^2/(n:ℝ)^2 := by
  have hn := p.plateau.npos
  rw [div_lt_div_iff₀ p.pos (by positivity)]
  linarith [mul_lt_mul_of_pos_left p.low (by positivity : 0 < π^2)]

theorem maximum (b : Fin n) (ht : 0 < t) (hne : t ≠ π^2/T) : F b t < F b (π^2/T) := by
  have hi : π^2/t ≠ T := fun e => hne (by rw [← e,flip_flip])
  have h := p.big.best b p.initial.le p.zero (flip_pos ht) hi
  rw [profile,flip_flip,profile] at h
  exact (log_lt_log_iff (value_pos b ht) (value_pos b (flip_pos p.pos))).mp h

theorem critical (b : Fin n) :
    deriv (F b) (π^2/T) = 0 ∧ deriv (deriv (F b)) (π^2/T) < 0 := by
  have hs := p.initial
  have hz := p.zero
  have ht := flip_pos p.pos
  have hp := p.plateau
  rw [← flip_flip T] at hs hz hp
  exact ⟨by rw [derivative b ht hp,hz,mul_zero],acceleration p.big b ht hs hz⟩

theorem rising (b : Fin n) (ht : 0 < t) (h : t < π^2/T) :
    0 < deriv (F b) t := by
  have hT := p.pos
  have hi : T < π^2/t := by rw [lt_div_iff₀ ht];linarith [(lt_div_iff₀ hT).mp h]
  rw [derivative b ht (p.plateau.mono hi.le)]
  have he := p.big.score_anti p.initial.le (p.initial.trans hi).le hi
  rw [p.zero] at he
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (value_pos b ht) ht)) he

theorem sinking (b : Fin n) (h : π^2/T < t) (hs : t ≤ 16*π^2/(n:ℝ)^2) :
    deriv (F b) t < 0 := by
  have hT := p.pos
  have ht := (flip_pos hT).trans h
  have hi : π^2/t < T := by rw [div_lt_iff₀ ht];linarith [(div_lt_iff₀ hT).mp h]
  have hn := p.plateau.npos
  have hx : start n ≤ π^2/t := by
    rw [start,le_div_iff₀ ht]
    linarith [(le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hs]
  rw [derivative b ht (p.big.plateau.mono hx)]
  have he := p.big.score_anti hx p.initial.le hi
  rw [p.zero] at he
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (value_pos b ht) ht)) he

end Peak
end
end HeatKernel.FirstFoot.ShortTime
