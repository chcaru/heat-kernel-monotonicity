/-
Even weak comparison of two points for arbitrarily small fixed times is
necessary and sufficient. It forces linear lower bounds on whole intervals
simultaneously on every time half-line and separately for every mixture.
-/
import FootCurvature.Necessity
import CommonRay.Schedule
import SmallRanks.Centering

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians MetricHeat

variable {d : ℕ} {t a e : ℝ}
variable {u v : ℕ → ℝ}
open SmallRanks MeasureTheory

def HalfLines (d : ℕ) (u v : ℕ → ℝ) :=
  ∀ a : ℝ, 0 < a → Works d (fun t : Set.Ici a => density t.val) (fun t => fast (d+2) t.val) u v

def AllMixtures (d : ℕ) (u v : ℕ → ℝ) :=
  ∀ (ν : Measure ℝ) (ρ : ℝ → ℝ), Centering (d+2) ν ρ →
    Works d (fun _ : Unit => renormalized ν ρ) (fun _ => 1) u v

theorem endpoint_test {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}
    (h : Works d F w u v) (i : ι) :
    ∀ᶠ k in atTop, F i (onAxis d (projection d-u k) (1-v k)) <
      F i (onAxis d (projection d-u k) 1) := by
  obtain ⟨c,hc,hh⟩ := h
  filter_upwards [hh] with k hk
  have hv := hk.2.1.2
  exact (hk.2.2 i).2 ⟨le_rfl,hv.le⟩ ⟨hv.le,le_rfl⟩ hv

theorem HalfLines.test (h : HalfLines d u v) : Test d u v := by
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (endpoint_test (h t ht) ⟨t,Set.mem_Ici.mpr le_rfl⟩).mono fun _ hk => hk.le

theorem AllMixtures.test (h : AllMixtures d u v) : Test d u v := by
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : ∀ᵐ s ∂Measure.dirac t, 0 < s := by
    simpa only [ae_dirac_eq,Filter.eventually_pure] using (show 0 < t from ht)
  obtain ⟨ha,_⟩ := finite_admissible (show 2 ≤ d+2 by omega) (ν := Measure.dirac t) Measure.dirac_ne_zero hp
  have hc : Centering (d+2) (Measure.dirac t) (fun _ => 0) :=
    ⟨ha,integrable_dirac (enorm_lt_top)⟩
  filter_upwards [endpoint_test (h _ _ hc) ()] with k hk
  simpa only [renormalized,integral_dirac,sub_zero,lane] using hk.le

theorem sharp (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    (Test d u v ↔ Tendsto (fun k => v k/u k) atTop (𝓝 0)) ∧
    (Test d u v ↔ HalfLines d u v) ∧ (Test d u v ↔ AllMixtures d u v) := by
  have h₁ := necessary hd hu hv hl
  have h₂ : Tendsto (fun k => v k/u k) atTop (𝓝 0) → HalfLines d u v :=
    fun hs _ ht => (time_terminal hd ht).works (fun _ => exp_pos _) hu (fun k => (hv k).1) hl hs
  refine ⟨⟨h₁,fun h => (h₂ h).test⟩,⟨h₂ ∘ h₁,HalfLines.test⟩,⟨?_,AllMixtures.test⟩⟩
  intro h ν ρ hν
  have hw := (mix_terminal hd hν.1).affine (g := renormalized ν ρ)
    (C := ∫ t, CommonRay.offset 1 t - ρ t ∂ν) zero_lt_one (fun _ hx => by
      rw [one_mul]; exact (hν.formula (by omega) hx).2)
  exact hw.works (fun _ => zero_lt_one) hu (fun k => (hv k).1) hl (h₁ h)

end
end HeatKernel.FirstFoot.FootCurvature
