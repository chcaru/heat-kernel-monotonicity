/-
Differentiate a positive mixture along any translated one-parameter
subgroup away from the pole. The integrated derivative is continuous
in the base point, including on all the singular strata.
-/
import CommonRay.Measure

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {X : Mat n} {ν : Measure ℝ}

def mixture (ν : Measure ℝ) (g : SU n) := ∫ t, density t g - offset 1 t ∂ν

def meanSpeed (hn : 0 < n) (ν : Measure ℝ) (X : Mat n) (g : SU n) :=
  ∫ t, velocity hn X t g ∂ν

theorem mixture_integrable (hn : 2 ≤ n) (hν : Admissible n ν) {g : SU n} (hg : g ≠ 1) :
    Integrable (fun t => density t g - offset 1 t) ν :=
  (kernel_bounds hn).integrable (by omega) hν g hg

theorem mixture_cont (hn : 2 ≤ n) (hν : Admissible n ν) {g : SU n} (hg : g ≠ 1) :
    ContinuousAt (mixture ν) g :=
  (kernel_bounds hn).average_cont (by omega) hν g hg

theorem speed_integrable (hn : 2 ≤ n) (hν : Admissible n ν) (hX : Tangent X)
    {g : SU n} (hg : g ≠ 1) :
    Integrable (fun t => velocity (by omega : 0 < n) X t g) ν := by
  simpa only [offset,ite_self,sub_zero] using
    (derivative_bounds hn hX).integrable (by omega) hν g hg

theorem mean_cont (hn : 2 ≤ n) (hν : Admissible n ν) (hX : Tangent X)
    {g : SU n} (hg : g ≠ 1) :
    ContinuousAt (meanSpeed (by omega : 0 < n) ν X) g := by
  unfold meanSpeed
  simpa only [offset,ite_self,sub_zero] using!
    (derivative_bounds hn hX).average_cont (by omega) hν g hg

theorem ray_cont (hX : PathInGroup X) : Continuous (ray X hX) :=
  (show Continuous (fun r => (ray X hX r).val) from
    continuous_iff_continuousAt.mpr fun r => (Turns.velocity X hX r).continuousAt).subtype_mk _

theorem mixture_deriv (hn : 2 ≤ n) (hν : Admissible n ν) (hX : Tangent X)
    (g : SU n) {r : ℝ} (hg : g * ray X hX.path r ≠ 1) :
    HasDerivAt (fun s => mixture ν (g * ray X hX.path s))
      (meanSpeed (by omega : 0 < n) ν X (g * ray X hX.path r)) r := by
  have hp : 0 < n := by omega
  let γ := fun s => g * ray X hX.path s
  let F := fun s t => density t (γ s) - offset 1 t
  let D := fun s t => velocity hp X t (γ s)
  obtain ⟨U,hu,_,hi,he⟩ := (derivative_bounds hn hX).majorant hp hν _ hg
  simp only [offset,ite_self,sub_zero] at he
  have hc : Continuous γ := continuous_const.mul (ray_cont _)
  have hs : γ ⁻¹' U ∈ 𝓝 r := hc.continuousAt hu
  have hm (s) : AEStronglyMeasurable (F s) ν := (kernel_bounds hn).measurable hν _
  have hd : AEStronglyMeasurable (D r) ν := (speed_integrable hn hν hX hg).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (Eventually.of_forall hm) (mixture_integrable hn hν hg) hd ?_ hi ?_).2
  · exact hν.support.mono fun t ht s hs' => he t ht (γ s) hs'
  exact hν.support.mono fun t ht s _ => (first hp ht hX g s).sub_const _

end
end HeatKernel.FirstFoot.CommonRay
