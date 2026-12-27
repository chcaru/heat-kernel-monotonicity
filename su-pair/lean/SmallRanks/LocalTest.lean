/-
An arbitrary time-dependent centering drops out of differences.
Absolute convergence is tested at points accumulating at the pole.
-/
import SmallRanks.Approach
import CommonRay.Maximal

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MeasureTheory

variable {n : ℕ} {ρ : ℝ → ℝ} {ν : Measure ℝ} {x y : SU n}

def ConvergesAt (ν : Measure ℝ) (ρ : ℝ → ℝ) (x : SU n) :=
  Integrable (fun t => density t x - ρ t) ν

def LocalTest (n : ℕ) (ν : Measure ℝ) (ρ : ℝ → ℝ) :=
  ∀ U ∈ 𝓝 (1:SU n), ∃ x ∈ U, x ≠ 1 ∧ ConvergesAt ν ρ x

def OffPole (n : ℕ) (ν : Measure ℝ) (ρ : ℝ → ℝ) :=
  ∀ x : SU n, x ≠ 1 → ConvergesAt ν ρ x

theorem OffPole.localTest (hn : 2 ≤ n) (hi : OffPole n ν ρ) : LocalTest n ν ρ := by
  intro U hu
  obtain ⟨x,hx,hx'⟩ := approach hn (P := fun g : SU n => g ∈ U) hu
  exact ⟨x,hx',hx,hi x hx⟩

theorem LocalTest.choose (hi : LocalTest n ν ρ) {P : SU n → Prop}
    (hp : ∀ᶠ x in 𝓝 1, P x) : ∃ x, x ≠ 1 ∧ ConvergesAt ν ρ x ∧ P x := by
  obtain ⟨x,hx,hx',h⟩ := hi {g | P g} hp
  exact ⟨x,hx',h,hx⟩

theorem LocalTest.somePoint (hi : LocalTest n ν ρ) : ∃ x : SU n, x ≠ 1 ∧ ConvergesAt ν ρ x := by
  obtain ⟨x,_,h⟩ := hi Set.univ univ_mem
  exact ⟨x,h⟩

theorem ConvergesAt.change_of_origin (hy : ConvergesAt ν ρ y) (hx : ConvergesAt ν ρ x) :
    Integrable (fun t => density t y - density t x) ν := by
  unfold ConvergesAt at hx hy
  refine (hy.sub hx).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]

theorem envelope_late (hn : 2 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    envelope n b t ≤ exp (CommonRay.gap n) * fast n t := by
  rw [CommonRay.envelope]
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr (gap_pos hn).le)
  rename_i hh
  rw [CommonRay.damp,fast,← exp_add,exp_le_exp]
  exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht.le).trans
    (by nlinarith [gap_pos hn,lt_of_not_ge hh])

end
end HeatKernel.FirstFoot.SmallRanks
