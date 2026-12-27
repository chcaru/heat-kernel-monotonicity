/-
Left translation preserves the heat equation. The derivative
of a product taken at opposite times integrates to zero.
-/
import MatrixHeat.Equation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K H : ℝ → SU n → ℝ}

def translate (g : SU n) (K : ℝ → SU n → ℝ) (s : ℝ) (x : SU n) := K s (g*x)

theorem rate_translate (h : Frame B) (g : SU n) (K : ℝ → SU n → ℝ) (s : ℝ) (x : SU n) :
    rate h (translate g K s) x = rate h (K s) (g*x) := by
  simp only [rate,Frame.operator,translate,mul_assoc]

theorem Equation.translate (hk : Equation h K) (g : SU n) :
    Equation h (MatrixHeat.translate g K) := by
  let A := fun p : ℝ × SU n => (p.1,g*p.2)
  have hc : Continuous A := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hm : Set.MapsTo A (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) :=
    fun _ hp => ⟨hp.1,trivial⟩
  refine ⟨?_,hk.joint.comp hc.continuousOn hm,?_,?_⟩
  · intro t ht
    obtain ⟨F,hf,he⟩ := hk.regular t ht
    refine ⟨fun M => F (g.val * M),hf.comp (contDiff_const.mul contDiff_id),fun x => he (g*x)⟩
  · simp only [rate_translate]
    simpa only [Function.comp_def,A] using hk.operator.comp hc.continuousOn hm
  · intro t ht x
    rw [rate_translate]
    exact hk.heat t ht _

theorem Equation.rate_cont (hk : Equation h K) (ht : 0 < t) : Continuous (rate h (K t)) := by
  have hc : Continuous (fun x : SU n => (t,x)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using hk.operator.comp_continuous hc (fun _ => ⟨ht,trivial⟩)

theorem balance (hn : 0 < n) (hk : Equation h K) (hh : Equation h H)
    {s : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ g, rate h (K s) g * H t g - K s g * rate h (H t) g ∂haar hn) = 0 := by
  rw [integral_sub,regular_green hn h (hk.regular s hs) (hh.regular t ht),sub_self]
  · exact haar_integrable hn ((hk.rate_cont hs).mul (hh.regular t ht).cont)
  · exact haar_integrable hn ((hk.regular s hs).cont.mul (hh.rate_cont ht))

end
end HeatKernel.FirstFoot.MatrixHeat
