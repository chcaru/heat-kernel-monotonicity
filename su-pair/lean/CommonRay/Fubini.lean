/-
The Mellin kernel is an L¹ function of the group variable. Fubini
identifies its pairing with any continuous test by a one-dimensional
absolutely convergent integral. No value at the pole is prescribed.
-/
import CommonRay.Pairing

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

theorem power_formula (β : ℝ) (F : ℝ → ℝ) :
    (∫ t, F t ∂powerLaw β) = ∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * F t := by
  rw [powerLaw,integral_withDensity_eq_integral_toReal_smul (power_measurable β)
    (power_finite β)]
  apply integral_congr_ae
  filter_upwards [power_ae β] with t ht
  rw [ht,smul_eq_mul]

theorem paired_potential (hn : 2 ≤ n) (a : SU n) (hf : Continuous f) (hb : 0 < β) :
    let hp : 0 < n := by omega
    Integrable (fun x => potential β (a⁻¹*x) * f x) (haar hp) ∧
    Integrable (pairing hp a f) (powerLaw β) ∧
    (∫ x, potential β (a⁻¹*x) * f x ∂haar hp) =
      (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * pairing hp a f t) / Gamma β := by
  have hp : 0 < n := by omega
  haveI : SFinite (powerLaw β) := by unfold powerLaw rayVolume; infer_instance
  have hj := paired_integrable hn a hf hb
  let F := fun t x => (heat t a x - 1) * f x
  have he : (fun x => potential β (a⁻¹*x) * f x) =
      fun x => (∫ t, F t x ∂powerLaw β) / Gamma β := by
    funext x
    dsimp only [F,heat]
    rw [integral_mul_const,power_formula,potential]
    ring
  dsimp only
  rw [he,integral_div,← power_formula]
  exact ⟨hj.integral_prod_right.div_const _,hj.integral_prod_left,
    congrArg (fun r => r / Gamma β) (integral_integral_swap (f := F) hj).symm⟩

theorem potential_mean (hn : 2 ≤ n) (a : SU n) (hb : 0 < β) :
    let hp : 0 < n := by omega
    Integrable (fun x => potential β (a⁻¹*x)) (haar hp) ∧
    (∫ x, potential β (a⁻¹*x) ∂haar hp) = 0 := by
  have hp : 0 < n := by omega
  obtain ⟨hi,_,he⟩ := paired_potential hn a (f := fun _ => 1) continuous_const hb
  simp only [mul_one] at hi he
  refine ⟨hi,he.trans ?_⟩
  have hz : ∀ t, 0 < t → pairing hp a (fun _ => 1) t = 0 := by
    intro t ht
    have hj := haar_integrable hp ((heat_from hp (canonical_frame ⟨0,hp⟩) a).regular t ht).cont
    simp only [pairing,mul_one,integral_sub hj (integrable_const 1),heat_mass hp ht,
      integral_const,probReal_univ,one_smul,sub_self]
  have hu : (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * pairing hp a (fun _ => 1) t) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hz _ ht,mul_zero]
    rfl
  rw [hu,zero_div]

end
end HeatKernel.FirstFoot.CommonRay
