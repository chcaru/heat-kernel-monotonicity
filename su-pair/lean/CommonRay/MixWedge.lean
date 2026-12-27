/-
For every positive mixture in the full convergence class there is a
triangular strip, with slope and width linear in the displacement.
The time support may accumulate at either end.
-/
import CommonRay.Wedge
import CommonRay.Guard
import CommonRay.Signs

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}

theorem mean_rate (hd : 2 ≤ d) (hν : Admissible (d+2) ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝[<] (projection d), A*(projection d-y) ≤
      meanSpeed (by omega) ν (axis d y) (endpoint d y) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  have hc := (mean_cont (by omega) hν (edge_tangent d) he).comp
    ((endpoint_cont d).continuousAt (x := projection d))
  obtain ⟨c,hc0,hc1⟩ := exists_between (mean_foot hd hν)
  have hs := hc.eventually (gt_mem_nhds hc0)
  refine ⟨-c,neg_pos.mpr hc1,?_⟩
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT hp] with y hy hh
  have hy' : y ∈ Set.Ioo (0:ℝ) 1 := ⟨hh.1,hh.2.trans (by linarith)⟩
  rw [mean_identity d hν hy']
  exact le_trans (le_of_eq (show -c * (projection d-y) = (y-projection d)*c by ring))
    (mul_le_mul_of_nonpos_left hy.le (sub_nonpos.mpr hh.2.le))

theorem mean_loss (d : ℕ) (hν : Admissible (d+2) ν)
    {r y : ℝ} (hr : r ≤ 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (hne : onAxis d y r ≠ 1)
    {M : ℝ → ℝ} (hi : Integrable M ν)
    (hb : ∀ t, 0 < t → ∀ s ∈ Set.Icc r 1, |bending (by omega) (axis d y) t (onAxis d y s)| ≤ M t) :
    meanSpeed (by omega) ν (axis d y) (endpoint d y) -
    deriv (fun s => mixture ν (onAxis d y s)) r ≤ (∫ t, M t ∂ν) * (1-r) := by
  have hn : 2 ≤ d+2 := by omega
  have hh : 1 * ray _ (axis_tangent d y).path r ≠ 1 := by rw [one_mul]; exact hne
  have he := (mixture_deriv hn hν (axis_tangent d y) 1 hh).deriv
  simp only [one_mul] at he
  have h₁ := speed_integrable hn hν (axis_tangent d y) (endpoint_ne d hy)
  have h₂ := speed_integrable hn hν (axis_tangent d y) hne
  unfold onAxis at *
  rw [he,meanSpeed,meanSpeed,← integral_sub h₁ h₂,← integral_mul_const]
  exact integral_mono_ae (h₁.sub h₂) (hi.mul_const _)
    (hν.support.mono fun t ht => loss ht d y hr (hb t ht))

theorem mix_terminal (hd : 2 ≤ d) (hν : Admissible (d+2) ν) :
    Terminal d (fun _ : Unit => mixture ν) (fun _ => 1) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  obtain ⟨A,hA,h₁⟩ := mean_rate hd hν
  obtain ⟨U,hU,M,hi,hM,h₂⟩ := guard d hν _ he
  obtain ⟨l,hl,h₃⟩ := strip d (inter_mem hU (eventually_ne_nhds he))
  refine triangular hd (fun _ => zero_lt_one) hl hA (integral_nonneg (μ := ν) hM) ?_
  filter_upwards [h₁,Ioo_mem_nhdsLT hp,h₃.filter_mono nhdsWithin_le_nhds] with y hy hh hU'
  intro _ r hr
  have hy' : y ∈ Set.Ioo (0:ℝ) 1 := ⟨hh.1,hh.2.trans (by linarith)⟩
  have hv := mean_loss d hν hr.2 hy' (hU' r hr).2 hi
    (fun t ht s hs => h₂ t ht y (Set.Ioo_subset_Icc_self hy') _
      (hU' s ⟨hr.1.trans hs.1,hs.2⟩).1)
  rw [mul_one]
  linarith

end
end HeatKernel.FirstFoot.CommonRay
