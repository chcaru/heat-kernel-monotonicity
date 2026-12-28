/-
The initial condition holds against every continuous real test, with
no class-function restriction.
-/
import ClassicalGroups.Mass

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

open MeasureTheory

variable {f : M.El → ℝ} (P : M.El)

theorem pole_bound (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, ∀ Q, |f Q - f P| ≤ ε + c * M.chord P Q ^ 2 := by
  let A := {Q | ε ≤ |f Q - f P|}
  have hc : IsCompact A :=
    (isClosed_le continuous_const ((hf.sub continuous_const).abs)).isCompact
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun Q => f Q - f P) (by fun_prop)
  by_cases hn : A.Nonempty
  · obtain ⟨U,hU,hu⟩ := hc.exists_isMinOn hn (M.continuous_penalty P).continuousOn
    have hp : 0 < M.chord P U ^ 2 := by
      apply sq_pos_of_ne_zero
      intro hz
      have hd := M.chord_lower P U
      rw [hz,mul_zero] at hd
      have hh := (M.dist_zero P U).mp (le_antisymm hd (M.dist_nn _ _))
      exact he.not_ge (by simpa [A,hh] using hU)
    refine ⟨|R| / M.chord P U ^ 2,fun Q => ?_⟩
    rcases lt_or_ge |f Q - f P| ε with hl|hl
    · exact hl.le.trans (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left he.le)
    calc
      _ ≤ R := hR Q (Set.mem_univ _)
      _ ≤ |R| := le_abs_self _
      _ = |R| / M.chord P U ^ 2 * M.chord P U ^ 2 := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu hl) (by positivity)
  exact ⟨0,fun Q => by simpa using (lt_of_not_ge (fun h => hn ⟨Q,h⟩) : |f Q - f P| < ε).le⟩

theorem source (hf : Continuous f) :
    Tendsto (fun t => ∫ Q, M.heat t P Q * f Q ∂probability M.T) (𝓝[>] 0) (𝓝 (f P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨c,hc⟩ := M.pole_bound P hf (half_pos he)
  have hl := (M.concentrates P).const_mul c
  rw [mul_zero] at hl
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (half_pos he))]
    with t (ht : 0 < t) (h : c * _ < ε/2)
  have hk := (M.heat_regular ht P).cont
  have h1 := integrable_prob (hk.fun_mul hf)
  have h2 := integrable_prob (hk.fun_mul (continuous_const (y := f P)))
  have h3 := integrable_prob (hk.fun_mul (continuous_const (y := ε/2)))
  have h4 := (integrable_prob (hk.fun_mul (M.continuous_penalty P))).const_mul c
  have hw := (norm_integral_le_integral_norm _).trans (integral_mono (h1.sub h2).norm
    (h3.add h4) (fun Q => by
      simp only [Pi.add_apply,Pi.sub_apply,← mul_sub,norm_mul,Real.norm_eq_abs,
        abs_of_pos (M.heat_pos ht P Q)]
      linarith [mul_le_mul_of_nonneg_left (hc Q) (M.heat_pos ht P Q).le]))
  simp only [Pi.sub_def,Pi.add_def,integral_sub h1 h2,integral_add h3 h4,integral_mul_const,
    integral_const_mul,M.mass ht P,one_mul] at hw
  rw [dist_eq_norm]
  exact hw.trans_lt (by linarith)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
