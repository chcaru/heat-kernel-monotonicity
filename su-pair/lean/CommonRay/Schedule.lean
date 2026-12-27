/-
A single rational prescription works eventually for each time
half-line, and eventually for each positive mixture whose integral
exists away from the pole. The threshold index can depend on the data.
-/
import CommonRay.TimeWedge
import CommonRay.Transfers
import CommonRay.Maximal

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}
variable {τ β : ℝ}

def Scheduled (d : ℕ) (f : SU (d+2) → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    let u := spacing k
    let y := projection d-u
    let J := Set.Icc (1-u^2) 1
    y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-u^2 ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ a : SU (d+2),
      let v := fun s => f (a⁻¹ * (a * onAxis d y s))
      (∀ r ∈ J, c*u ≤ deriv v r) ∧ StrictMonoOn v J

theorem Terminal.single {f : SU (d+2) → ℝ}
    (hf : Terminal d (fun _ : Unit => f) (fun _ => 1)) : Scheduled d f := by
  obtain ⟨c,hc,hh⟩ := hf.rational (fun _ => zero_lt_one)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with k hk
  refine ⟨hk.1,hk.2.1,fun a => ?_⟩
  simpa only [inv_mul_cancel_left,mul_one] using hk.2.2 ()

theorem schedule_times (hd : 2 ≤ d) (ha : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      let u := spacing k
      let y := projection d-u
      let J := Set.Icc (1-u^2) 1
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-u^2 ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ a : SU (d+2), ∀ t, τ ≤ t →
        let v := fun s => heat t a (a * onAxis d y s)
        (∀ r ∈ J, c*u*fast (d+2) t ≤ deriv v r) ∧ StrictMonoOn v J := by
  obtain ⟨c,hc,hh⟩ := (time_terminal hd ha).rational (fun _ => exp_pos _)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with k hk
  refine ⟨hk.1,hk.2.1,fun a t ht => ?_⟩
  simpa only [heat,inv_mul_cancel_left] using hk.2.2 ⟨t,ht⟩

theorem schedule_mixture (hd : 2 ≤ d) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : OffPoleIntegral (d+2) ν) : Scheduled d (mixture ν) :=
  (mix_terminal hd ((maximal (by omega) hne hp).mp hi)).single

theorem schedule_finite (hd : 2 ≤ d) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) : Scheduled d (fun x => ∫ t, density t x ∂ν) :=
  (raw_terminal hd hne hp).single

theorem schedule_fractional (hd : 2 ≤ d) (hb : 0 < β) : Scheduled d (potential β) :=
  (potential_terminal hd hb).single

end
end HeatKernel.FirstFoot.CommonRay
