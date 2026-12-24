/-
Absolute series arithmetic for the alternating Laurent coefficients.
-/
import FirstFoot.SampleEntire
import FirstFoot.Wronskian

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {f g : ℤ → ℝ}

theorem rapid_smul (hf : Rapid f) (a : ℝ) : Rapid (a • f) := by
  intro x
  rw [stretch_smul]
  exact (hf _).mul_left _

theorem rapid_twist (hf : Rapid f) : Rapid (twist f) := by
  intro x
  rw [← twist_stretch]
  exact twist_sum (hf x)

theorem rapid_conv (hf : Rapid f) (hg : Rapid g) : Rapid (conv f g) := by
  intro x
  rw [stretch_conv]
  exact conv_summable (hf _) (hg _)

theorem rapid_add (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) := by
  intro x
  refine ((hf x).add (hg x)).congr fun i => ?_
  simp [stretch,mul_add]

theorem series_add (hf : Rapid f) (hg : Rapid g) (c : ℝ) (z : ℂ) :
    series c (f+g) z = series c f z + series c g z := by
  exact HasSum.tsum_eq (((term_sum hf c z).add (term_sum hg c z)).congr_fun
    fun k => by simp [term,add_mul])

theorem series_sub (hf : Rapid f) (hg : Rapid g) (c : ℝ) (z : ℂ) :
    series c (f-g) z = series c f z - series c g z := by
  exact HasSum.tsum_eq (((term_sum hf c z).sub (term_sum hg c z)).congr_fun
    fun k => by simp [term,sub_mul])

theorem series_mul (hf : Rapid f) (hg : Rapid g) (c : ℝ) (z : ℂ) :
    series c (conv f g) z = series c f z * series c g z := by
  obtain ⟨x,t,rfl⟩ : ∃ x t, z = pt x t := ⟨_,_,(Complex.re_add_im z).symm⟩
  rw [expand,expand,expand,stretch_conv,Contour.mul (hf _) (hg _)]

theorem series_scale (c a : ℝ) (f : ℤ → ℝ) (z : ℂ) :
    series c (a • f) z = (a:ℂ) * series c f z := by
  rw [series,series,← tsum_mul_left]
  exact tsum_congr fun k => by simp [term,mul_assoc]

def halfTurn : ℂ := (π:ℂ)*Complex.I

theorem twist_phase (k : ℤ) :
    Complex.exp ((k:ℂ)*halfTurn) = (((-1:ℝ)^k.natAbs:ℝ):ℂ) := by
  rw [sign_cos]
  apply Complex.ext <;> simp [-Complex.ofReal_cos,halfTurn,Complex.exp_re,Complex.exp_im,sin_int_mul_pi]

theorem series_twist (c : ℝ) (f : ℤ → ℝ) (z : ℂ) :
    series c (twist f) z = series c f (z+halfTurn) := by
  refine tsum_congr fun i => ?_
  rw [term,term,twist,Complex.ofReal_mul,
    show (i:ℂ)*(z+halfTurn-c) = i*(z-c)+i*halfTurn by ring,Complex.exp_add,twist_phase]
  ring

theorem twist_scalar (a : ℝ) (f : ℤ → ℝ) : twist (a • f) = a • twist f := by
  funext k
  simp [twist,mul_left_comm]

theorem twisted_wr (p q : ℤ → ℝ) : twist (wronskian p q) = wronskian (twist p) (twist q) := by
  rw [wronskian,wronskian,D_twist,D_twist,← twist_conv,← twist_conv,← twist_conv]
  funext k
  simp [twist,mul_add,mul_sub]

end Sampling

end
end HeatKernel.FirstFoot
