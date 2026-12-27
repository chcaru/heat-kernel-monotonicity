/-
Convergence is independent of the choice of subtraction up to an
integrable function of time. This includes uncentered finite mixtures.
-/
import SmallRanks.Origin

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MeasureTheory

variable {n : ℕ} {ρ : ℝ → ℝ} {ν : Measure ℝ}

def renormalized (ν : Measure ℝ) (ρ : ℝ → ℝ) (x : SU n) := ∫ t, density t x - ρ t ∂ν

def Centering (n : ℕ) (ν : Measure ℝ) (ρ : ℝ → ℝ) :=
  Admissible n ν ∧ Integrable (fun t => CommonRay.offset 1 t - ρ t) ν

theorem LocalTest.centering (hn : 2 ≤ n) (hi : LocalTest n ν ρ)
    (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) : Centering n ν ρ := by
  have ha := hi.admissible hn hne hp
  obtain ⟨x,hx,hix⟩ := hi.somePoint
  unfold ConvergesAt at hix
  refine ⟨ha,(hix.sub (mixture_integrable hn ha hx)).congr (ae_of_all _ fun t => ?_)⟩
  rw [Pi.sub_apply]
  ring

theorem Centering.formula (hn : 2 ≤ n) (hi : Centering n ν ρ) {x : SU n} (hx : x ≠ 1) :
    ConvergesAt ν ρ x ∧ renormalized ν ρ x = mixture ν x + (∫ t, CommonRay.offset 1 t - ρ t ∂ν) := by
  have he : (fun t => density t x - ρ t) =
      fun t => (density t x - CommonRay.offset 1 t) + (CommonRay.offset 1 t - ρ t) := by
    funext t
    ring
  have hx' := mixture_integrable hn hi.1 hx
  rw [ConvergesAt,renormalized,he,integral_add hx' hi.2]
  exact ⟨hx'.fun_add hi.2,rfl⟩

theorem Centering.offPole (hn : 2 ≤ n) (hi : Centering n ν ρ) :
    OffPole n ν ρ := fun _ hx => (hi.formula hn hx).1

theorem local_criterion (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    (LocalTest n ν ρ ↔ Centering n ν ρ) ∧ (OffPole n ν ρ ↔ LocalTest n ν ρ) :=
  ⟨⟨fun hi => hi.centering hn hne hp,fun hi => (hi.offPole hn).localTest hn⟩,
    ⟨fun hi => hi.localTest hn,fun hi => (hi.centering hn hne hp).offPole hn⟩⟩

theorem absolute_criterion (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    OffPoleIntegral n ν ↔ Admissible n ν :=
  ⟨fun hi => ((show OffPole n ν (CommonRay.offset 1) from hi).localTest hn).admissible hn hne hp,
    fun hν _ hg => mixture_integrable hn hν hg⟩

end
end HeatKernel.FirstFoot.SmallRanks
