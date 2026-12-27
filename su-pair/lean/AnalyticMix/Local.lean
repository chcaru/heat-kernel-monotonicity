/-
Even absolute convergence along a single sequence of distinct
pairs tending to the diagonal suffices. Both arguments may vary.
-/
import SmallRanks.Centering

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

def Along (a : SU n) (ν : Measure ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ p : ℕ → SU n × SU n, (∀ j, (p j).1 ≠ (p j).2 ∧
    Integrable (fun t => heat t (p j).1 (p j).2 - ρ t) ν) ∧
    Tendsto p atTop (𝓝 (a,a))

theorem sequence_test : (∃ x : ℕ → SU n, (∀ j, x j ≠ 1 ∧ ConvergesAt ν ρ (x j)) ∧
    Tendsto x atTop (𝓝 1)) ↔ LocalTest n ν ρ :=
  (mem_closure_iff_seq_limit (s := {x : SU n | x ≠ 1 ∧ ConvergesAt ν ρ x})).symm.trans
    mem_closure_iff_nhds

theorem along_iff (a : SU n) : Along a ν ρ ↔ LocalTest n ν ρ := by
  rw [← sequence_test]
  constructor
  · rintro ⟨p,hp,ht⟩
    refine ⟨fun j => (p j).1⁻¹ * (p j).2,
      fun j => ⟨inv_mul_eq_one.not.mpr (hp j).1,(hp j).2⟩,?_⟩
    have hc : Continuous (fun z : SU n × SU n => z.1⁻¹ * z.2) :=
      continuous_fst.inv.mul continuous_snd
    have hh := hc.tendsto (a,a)
    rw [inv_mul_cancel] at hh
    exact hh.comp ht
  rintro ⟨x,hx,ht⟩
  refine ⟨fun j => (a,a*x j),fun j => ?_,?_⟩
  · simpa only [ne_eq,left_eq_mul,heat,inv_mul_cancel_left,ConvergesAt] using hx j
  have hh := (continuous_const.prodMk (continuous_const.mul continuous_id) :
    Continuous (fun y : SU n => (a,a*y))).tendsto 1
  rw [mul_one] at hh
  exact hh.comp ht

end
end HeatKernel.FirstFoot.AnalyticMix
