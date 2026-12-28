/-
Regular angles are dense, since the Jacobian is analytic and has
positive total mass. This permits cancellation in continuous identities.
-/
import ClassicalGroups.ExtendedTime

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable (G : Family)

theorem jacobian_analytic : AnalyticOnNhd ℝ (G.jacobian (r := r)) Set.univ := by
  intro θ _
  have hp (i : Fin r) (z : Coord r) : AnalyticAt ℝ (fun u : Coord r => u i) z :=
    (ContinuousLinearMap.proj i : Coord r →L[ℝ] ℝ).analyticAt z
  have h (i : Fin r) : AnalyticAt ℝ (fun u : Coord r => G.weight (u i)) θ := by
    cases G
    · exact analyticAt_const
    · exact analyticAt_const.fun_sub (Real.analyticAt_cos.comp (hp i θ))
    · exact analyticAt_const.fun_mul ((Real.analyticAt_sin.comp (hp i θ)).pow 2)
  have he : AnalyticAt ℝ (@denom r) θ := by
    have hv : AnalyticAt ℝ (delta (R := ℝ) (r := r)) (coords θ) := by
      unfold delta
      simp only [Matrix.det_vandermonde]
      exact Finset.analyticAt_fun_prod _ fun i _ => Finset.analyticAt_fun_prod _
        fun j _ => (hp j _).fun_sub (hp i _)
    exact hv.comp (coords_analytic θ)
  exact (Finset.analyticAt_fun_prod univ (fun i _ => h i)).mul (he.pow 2)

theorem jacobian_dense (θ : Coord r) : ∃ᶠ u in 𝓝 θ, G.jacobian u ≠ 0 := by
  by_contra hh
  have he : G.jacobian =ᶠ[𝓝 θ] (fun _ => 0) := by simpa [Filter.EventuallyEq] using hh
  have hz := (jacobian_analytic G).eq_of_eventuallyEq analyticOnNhd_const he
  have h := G.weyl_one r
  rw [G.weyl_integral] at h
  simp [hz] at h

theorem cancel_jacobian {f g : Coord r → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, G.jacobian u * f u = G.jacobian u * g u) (θ : Coord r) :
    f θ = g θ := by
  by_contra he
  obtain ⟨u,hu,hm⟩ := ((jacobian_dense G θ).and_eventually
    ((hf.sub hg).continuousAt.eventually_ne (sub_ne_zero.mpr he))).exists
  exact hm (sub_eq_zero.mpr (mul_left_cancel₀ hu (h u)))
end Polar
end
end HeatKernel.ClassicalGroups
