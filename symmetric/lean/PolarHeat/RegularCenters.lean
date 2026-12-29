/-
The regular radial comparison suffices on a dense set of centers.
-/
import PolarHeat.RadialDoubling
import PolarHeat.MetricTransfer

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame

namespace RadialMetric
variable (D : RadialMetric R T)

lemma regular_ray (R : ι → Factor V) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[≠] 1, Regular R (t • x) := by
  unfold JacobiFrame.Regular
  rw [Filter.eventually_all]
  intro i
  let u := π*⟪(R i).a,x⟫
  simp only [real_inner_smul_right,mul_left_comm π]
  change ∀ᶠ t : ℝ in 𝓝[≠] 1,sinc (t*u) ≠ 0
  by_cases h : u = 0
  · simp [h]
  have hi : ∀ᶠ t : ℝ in 𝓝[≠] 1,sin (t*u) ≠ 0 := by
    by_cases hs : sin u = 0
    · have ht : Tendsto (fun t : ℝ => t*u-u) (𝓝[≠] 1) (𝓝 0) := by
        simpa [u] using! ((continuous_id.mul continuous_const |>.sub
          (continuous_const (y := u)) : Continuous fun t : ℝ => t*u-u).tendsto 1).mono_left
            (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),
        self_mem_nhdsWithin] with t hd hn
      intro hz
      have ht' := (sin_eq_zero_iff_of_lt_of_lt hd.1 hd.2).mp (by rw [sin_sub,hz,hs];ring)
      exact hn (mul_right_cancel₀ h (show t*u=1*u by linarith))
    have ht : Tendsto (fun t : ℝ => sin (t*u)) (𝓝[≠] 1) (𝓝 (sin u)) := by
      simpa using! ((show Continuous fun t : ℝ => sin (t*u) by fun_prop).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
    exact ht.eventually_ne hs
  filter_upwards [hi] with t ht
  have hu : t*u ≠ 0 := fun he => ht (by rw [he,sin_zero])
  rw [sinc_of_ne_zero hu]
  exact div_ne_zero ht hu

include D in
lemma represent (y : X) : ∃ (e : X ≃ᵢ X) (x : V), e T.pole = T.pole ∧ e (T.chart x) = y := by
  obtain ⟨g,hg,h₀,h₁⟩ := M.joining T.pole y
  obtain ⟨f,hf,v,-,-,he⟩ := M.lift_segment hg
  obtain ⟨e,rfl⟩ := D.conjugate _ _ hf
  have hp := he 1 (by simp)
  rw [h₁,one_smul] at hp
  refine ⟨e,v,?_,hp.symm⟩
  have hc := M.center _ _ hf
  rwa [Function.comp_apply,M.center _ _ T.mem,h₀] at hc

end RadialMetric
end
end PolarHeat
