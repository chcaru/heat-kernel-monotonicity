/-
Return to the winding product in the real shift variable.
-/
import ClassicalGroups.ShiftMeasure
import ClassicalGroups.SizeProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Weyl

def normalization (n : ℕ) (t : ℝ) :=
  √((n:ℝ)*t/π) * (exp (t*rhoSq n) / factorials n ^ 2)

theorem volume_eq (m : Config n) :
    volume m = Transitions.size m ^ 2 * factorials n ^ 2 / n.factorial := by
  unfold volume
  rw [Moves.product,div_pow,div_mul_cancel₀ _ (sq_pos_of_pos (factorials_pos _)).ne',
    Matrix.det_vandermonde]
  simp only [← prod_pow,Function.comp_apply,coord]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

theorem translate (t s : ℝ) (m : Config n) :
    gaussian 0 t s m = ((exp (t*rhoSq n) / factorials n ^ 2 * mass t s m:ℝ):ℂ) := by
  have he : Winding.Q (s:ℂ) m = (Q s m:ℂ) := by
    simp only [Winding.Q,Q,coord,y,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    push_cast;ring
  rw [gaussian,pow_zero,one_mul,he,
    show -(t:ℂ)*(↑(Q s m)-(rhoSq n:ℂ)) = (↑(t*rhoSq n):ℂ)+↑(-t*Q s m) by push_cast;ring,
    Complex.exp_add,← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.ofReal_inj,mass,volume_eq]
  have := factorials_pos n
  field_simp

theorem E_eq (n : ℕ) (ht : 0 < t) (s : ℝ) :
    E n 0 t s = ((normalization n t * H n t s:ℝ):ℂ) := by
  rw [E,normalization,mul_assoc,← (mass_sum n ht s).tsum_eq,← tsum_mul_left (a := exp (t*rhoSq n) / factorials n ^ 2),
    Complex.ofReal_mul,Complex.ofReal_tsum]
  congr 1
  exact tsum_congr (translate t s)

def phase (s : ℝ) := Complex.exp (Sampling.turn * s)
def P (x : ℝ) := sin (π*x)^2
def damp (a : ℝ) := 4*a/(1+a)^2

theorem phase_pair (s a : ℝ) (ha : 0 < a) :
    twoBits (phase s) a = ((1-damp a * P s:ℝ):ℂ) := by
  let x := 2 * (π*s)
  have hp : phase s = Complex.exp ((x:ℂ)*Complex.I) := by
    rw [phase,Sampling.turn];dsimp only [x];push_cast;congr 1;ring
  have hc : phase s + (phase s)⁻¹ = 2*((1-2*P s:ℝ):ℂ) := by
    rw [hp,← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
    dsimp only [x,P]
    rw [Real.cos_two_mul',cos_sq']
    push_cast;ring
  have he := Complex.exp_ne_zero (Sampling.turn * s)
  change phase s ≠ 0 at he
  rw [twoBits,show (1+(a:ℂ)*phase s)*(1+(a:ℂ)*(phase s)⁻¹) =
      1 + a*(phase s + (phase s)⁻¹)+(a:ℂ)^2 by field_simp;ring,hc]
  unfold damp
  push_cast
  have hd : (1:ℂ)+(a:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ)+a ≠ 0 by positivity)
  field_simp;ring
end
end HeatKernel.FirstFoot.Ensemble
