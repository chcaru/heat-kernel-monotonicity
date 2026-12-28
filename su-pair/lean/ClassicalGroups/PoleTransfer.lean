/-
A heat equation bound at the pole and its relation to the mean of the winding determinant.
-/
import ClassicalGroups.ProfileCenter

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q : ℝ}

theorem pole_response (b : Fin n) (ht : 0 < t) :
    ((n:ℝ)-1/n)*(6-n*t)*amplitude n 0 t 0 ≤
      12*(t/n)*amplitude n 1 t 0 := by
  have hl : Bridge.Alcove (0:Vec n) := by simp [Bridge.Alcove]
  have he : Weyl.groupPoint b (0:Vec n) = Transitions.scalar b 0 := by
    apply Subtype.ext
    change Turns.point (Weyl.chart b 0) = Turns.point _
    rw [Weyl.chart_fixed b (by simp)]
    congr 1
    ext i
    simp [Transitions.lift,Lattice.move]
  have hh := Bridge.bound_slope b hl ht
  rw [he,show Bridge.sq (0:Vec n)=0 by simp [Bridge.sq],mul_zero,zero_div,add_zero] at hh
  have hp := Fin.pos b
  rw [div_le_iff₀ (MatrixHeat.density_pos hp ht _)] at hh
  rw [amplitude,spectrum_zero b ht,Complex.ofReal_re,amplitude,spectrum_one b ht,
    Complex.neg_re,Complex.ofReal_re]
  field_simp at hh ⊢
  linarith only [hh]

theorem theta_cost (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    standard n t ≤ (1+2*q+2*band q)*amplitude n 0 t 0 := by
  have hn := Fin.pos b
  have h := zero_sum b ht (by decide : 0 ≤ 1)
  rw [ordinary_zero ht] at h
  have hh := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one,zero_add,Nat.cast_one,add_assoc] at hh
  have h0 := (exp_pos _).le.trans hq
  have ha := (abs_nonneg _).trans (amplitude_bound hn ht 0 0)
  have hb := tail_of_two (f := pair n t) hh ha h0 hu fun k hk => by
    apply le_trans _ (powerPair_le b ht hq k)
    rw [powerPair]
    exact le_mul_of_one_le_left (pair_pos b ht k).le (by
      have h' : (2:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith)
  have he := (le_abs_self _).trans (harmonic_nat hn ht 0 hq 1)
  norm_num at he
  unfold band
  linarith only [he,hb]


def polePrice (n : ℕ) (t : ℝ) := t/n*amplitude n 1 t 0 / standard n t
def currentPrice (n : ℕ) (t : ℝ) := t/n*C n t
def pressure (n : ℕ) (t : ℝ) := t/n*(fraction n t * bump n t)

theorem pole_cover (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) {w : ℝ} (hw : 0 ≤ w)
    (h : 12*w*(1+2*q+2*band q) ≤ ((n:ℝ)-1/n)*(6-n*t)) :
    w ≤ polePrice n t := by
  rw [polePrice,le_div_iff₀ (standard_pos (Fin.pos b) ht)]
  have ha := (abs_nonneg _).trans (amplitude_bound (Fin.pos b) ht 0 0)
  linarith only [mul_le_mul_of_nonneg_right h ha,pole_response b ht,
    mul_le_mul_of_nonneg_left (theta_cost b ht hq hu) hw]
end
end HeatKernel.FirstFoot.Ensemble
