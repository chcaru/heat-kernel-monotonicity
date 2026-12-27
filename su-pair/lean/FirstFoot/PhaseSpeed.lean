/-
Removing a common angular velocity b from a special unitary curve adds
n b² to its squared Frobenius speed. Bound any weighted sum of angles.
-/
import FirstFoot.ColumnAngle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix Finset Complex Filter Real
open scoped ComplexConjugate Topology

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {s ρ : ℝ} {g : ℝ → Mat n} {V : Mat n}

def colVec (A : Mat n) (j : Fin n) : Fin n → ℂ := fun i => A i j

def speedSq (A : Mat n) : ℝ := ∑ j, energy (colVec A j)

theorem speedSq_nonneg (A : Mat n) : 0 ≤ speedSq A :=
  sum_nonneg fun _ _ => energy_nonneg _

def turn (a : ℝ) : ℂ := Complex.exp ((a:ℂ) * I)

def rotate (a : ℝ) (A : Mat n) : Mat n := Matrix.of fun i j => turn (-a) * A i j

def moving (b : ℝ) (A V : Mat n) : Mat n :=
  Matrix.of fun i j => V i j - (b:ℂ) * I * A i j

theorem turn_norm (a : ℝ) : Complex.normSq (turn a) = 1 := by
  rw [turn,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem rotate_column (a : ℝ) (A : Mat n) (j : Fin n) :
    energy (colVec (rotate a A) j) = energy (colVec A j) := by
  simp only [energy,colVec,rotate,of_apply,map_mul,turn_norm,one_mul]

theorem VelocityAt.rotated {f : ℝ → ℝ} {b : ℝ} (hg : VelocityAt g V s)
    (hf : HasDerivAt f b s) :
    VelocityAt (fun r => Turns.rotate (f r) (g r))
      (Turns.rotate (f s) (moving b (g s) V)) s := by
  intro i j
  unfold Turns.rotate moving turn
  simp only [of_apply]
  convert! ((hf.neg.ofReal_comp.mul_const I).cexp.mul (hg i j)) using 1
  simp only [Pi.neg_apply,ofReal_neg]
  ring

theorem moving_entry (b : ℝ) (x v : ℂ) :
    Complex.normSq (v - (b:ℂ)*I*x) =
      Complex.normSq v + b^2 * Complex.normSq x - (2*b) * (conj x*v).im := by
  simp [Complex.normSq_apply,mul_re,mul_im]
  ring

theorem VelocityAt.speed (hg : VelocityAt g V s)
    (hu : ∀ᶠ r in 𝓝 s, g r ∈ specialUnitaryGroup (Fin n) ℂ) (a b : ℝ) :
    speedSq (rotate a (moving b (g s) V)) = speedSq V + n*b^2 := by
  have hc := congrArg Complex.im (hg.trace_zero hu)
  simp only [im_sum,zero_im] at hc
  simp only [speedSq,rotate_column]
  simp only [energy,colVec,moving,of_apply,moving_entry,
    sum_sub_distrib,sum_add_distrib,← mul_sum,hc,unit_column hu.self_of_nhds,
    mul_zero,sub_zero,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def angles (a : Fin n → ℝ) (ρ : ℝ) (A : Mat n) : ℝ :=
  ∑ j, a j * Real.arccos (ρ * (A j j).re)

theorem VelocityAt.angles_bound (hg : VelocityAt g V s)
    (hu : ∀ᶠ r in 𝓝 s, ∀ j, energy (colVec (g r) j) = 1)
    (a : Fin n → ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ w, HasDerivAt (fun r => angles a ρ (g r)) w s ∧
      w^2 ≤ (∑ j, a j ^ 2) * speedSq V := by
  have he (j : Fin n) := dangle (f := fun r => colVec (g r) j)
    (v := colVec V j) (fun i => hg i j) (hu.mono fun _ h => h j) hr hr' j
  choose d hd hb using he
  refine ⟨_,HasDerivAt.fun_sum (fun i _ => (hd i).const_mul (a i)),?_⟩
  exact (sum_mul_sq_le_sq_mul_sq univ a d).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hb i))
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem VelocityAt.shift_bound {f : ℝ → ℝ} {b : ℝ} (hg : VelocityAt g V s)
    (hu : ∀ᶠ r in 𝓝 s, g r ∈ specialUnitaryGroup (Fin n) ℂ)
    (hf : HasDerivAt f b s) (a : Fin n → ℝ) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ w, HasDerivAt (fun r => angles a ρ (rotate (f r) (g r))) w s ∧
      w^2 ≤ (∑ j, a j ^ 2) * (speedSq V + n*b^2) := by
  rw [← hg.speed hu (f s) b]
  refine (hg.rotated hf).angles_bound ?_ a hr hr'
  filter_upwards [hu] with r hr
  intro j
  rw [rotate_column]
  exact unit_column hr j

end
end HeatKernel.FirstFoot.Turns
