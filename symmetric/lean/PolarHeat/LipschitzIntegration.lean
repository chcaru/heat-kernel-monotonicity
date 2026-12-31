/-
Testing divergence by an arbitrary compactly supported differentiable cutoff, with local integrability of the trace.
-/
import PolarHeat.LipschitzFlux

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

theorem flux_integral (ha : LocallyLipschitz A) (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) :
    let g := fun x => fderiv ℝ f x (A x) + f x * divergence A x
    Integrable g ∧ (∫ x, g x) = 0 := by
  let U (i : ι) := fun x => fderiv ℝ f x (e i) * ⟪A x,e i⟫ + f x * traceTerm A (e i) x
  have he : (fun x => fderiv ℝ f x (A x) + f x * divergence A x) =
      fun x => ∑ i, U i x := by
    funext x
    have hh := congrArg (fderiv ℝ f x) ((stdOrthonormalBasis ℝ V).sum_repr' (A x))
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    rw [← hh,divergence,mul_sum]
    unfold U
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_comm,mul_comm]
  have hu (i) (_ : i ∈ univ) : Integrable (U i) := (flux_direction ha hf hk (e i)).1
  dsimp only
  rw [he,integral_finsetSum _ hu]
  exact ⟨integrable_finsetSum _ hu,sum_eq_zero fun i _ => (flux_direction ha hf hk (e i)).2⟩

theorem flux_finite (hc : IsCompact S) (ha : LocallyLipschitz A) :
    IntegrableOn (divergence A) S := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:V)
  let b : ContDiffBump (0:V) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  apply (flux_integral ha (b.contDiff (n := 1)) b.hasCompactSupport).1.integrableOn.congr_fun
    _ hc.measurableSet
  intro x hx
  have he := b.eventuallyEq_one_of_mem_ball (show x ∈ ball (0:V) b.rIn from
    lt_of_le_of_lt (hr hx) (show r < |r|+1 by linarith [le_abs_self r]))
  simp only [he.fderiv_eq (𝕜 := ℝ),he.self_of_nhds]
  simp

end
end PolarHeat.Chamber
