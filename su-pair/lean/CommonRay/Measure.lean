/-
Measures may accumulate at zero and may have infinite total mass.
Integrability only tests arbitrarily weak exponential damping at zero and the first
spectral decay rate at infinity.
-/
import CommonRay.Control

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {X : Mat n} {F : ℝ → SU n → ℝ} {L : ℝ} {ν : Measure ℝ}

structure Admissible (n : ℕ) (ν : Measure ℝ) : Prop where
  nonzero : ν ≠ 0
  support : ∀ᵐ t ∂ν, 0 < t
  moment : ∀ b : ℝ, 0 < b → Integrable (envelope n b) ν

theorem envelope_measurable (n : ℕ) (b : ℝ) : Measurable (envelope n b) := by
  unfold envelope fast damp
  exact Measurable.ite measurableSet_Ici
    (measurable_id.neg.mul measurable_const).exp (measurable_const.div measurable_id).exp

theorem damp_le_power {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (k : ℕ) :
    damp b t ≤ (k.factorial:ℝ) / b^k * t^k := by
  have hh := pow_div_factorial_le_exp (b/t) (div_pos hb ht).le k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow] at hh
  rw [damp,neg_div,exp_neg]
  have he := exp_pos (b/t)
  field_simp at hh ⊢
  linarith

theorem Admissible.of_moment (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : ∃ k : ℕ, Integrable (weight n k) ν) : Admissible n ν := by
  refine ⟨hne,hp,fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := hi
  refine (hk.const_mul (max 1 ((k.factorial:ℝ) / b^k))).mono'
    (envelope_measurable n b).aestronglyMeasurable ?_
  filter_upwards [hp] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (envelope_pos _ _ _),envelope,weight]
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _)
  exact (damp_le_power hb ht k).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos ht k).le)

theorem offset_measurable (L : ℝ) : Measurable (offset L) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem Bounds.measurable (h : Bounds F L) (hν : Admissible n ν) (g : SU n) :
    AEStronglyMeasurable (fun t => F t g - offset L t) ν := by
  have hc : ContinuousOn (fun t => F t g) (Set.Ioi 0) :=
    h.joint.comp (f := fun t : ℝ => (t,g)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,Set.mem_univ _⟩)
  have he := hc.aestronglyMeasurable (μ := ν) measurableSet_Ioi
  rw [Measure.restrict_eq_self_of_ae_mem (s := Set.Ioi 0) hν.support] at he
  exact he.sub (offset_measurable L).aestronglyMeasurable

theorem Bounds.majorant (h : Bounds F L) (hn : 0 < n) (hν : Admissible n ν)
    (g : SU n) (hg : g ≠ 1) :
    ∃ U ∈ 𝓝 g, ∃ f, Integrable f ν ∧
      (∀ t, 0 < t → ∀ x ∈ U, ‖F t x - offset L t‖ ≤ f t) := by
  obtain ⟨b,hb,U,hu,A,_,he⟩ := h.control hn g hg
  exact ⟨U,hu,_,(hν.moment b hb).const_mul A,he⟩

theorem Bounds.integrable (h : Bounds F L) (hn : 0 < n) (hν : Admissible n ν)
    (g : SU n) (hg : g ≠ 1) :
    Integrable (fun t => F t g - offset L t) ν := by
  obtain ⟨U,hu,_,hi,he⟩ := h.majorant hn hν g hg
  exact hi.mono' (h.measurable hν g) (hν.support.mono fun t ht => he t ht g (mem_of_mem_nhds hu))

theorem Bounds.average_cont (h : Bounds F L) (hn : 0 < n) (hν : Admissible n ν)
    (g : SU n) (hg : g ≠ 1) :
    ContinuousAt (fun x => ∫ t, F t x - offset L t ∂ν) g := by
  obtain ⟨U,hu,f,hi,he⟩ := h.majorant hn hν g hg
  refine tendsto_integral_filter_of_dominated_convergence (F := fun x t => F t x - offset L t)
    f (Eventually.of_forall (h.measurable hν)) ?_ hi ?_
  · filter_upwards [hu] with x hx
    exact hν.support.mono fun t ht => he t ht x hx
  filter_upwards [hν.support] with t ht
  have hc : Continuous (fun x => F t x) := continuousOn_univ.mp
    (h.joint.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,Set.mem_univ _⟩))
  exact (hc.sub continuous_const).tendsto g

theorem negative_mean {f : ℝ → ℝ} (hν : ν ≠ 0) (hi : Integrable f ν)
    (hf : ∀ᵐ t ∂ν, f t < 0) : (∫ t, f t ∂ν) < 0 := by
  haveI := ae_neBot.mpr hν
  have hn : 0 ≤ᵐ[ν] -f := hf.mono fun t ht => neg_nonneg.mpr ht.le
  have he : 0 < ∫ t, (-f) t ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) (fun hz => ?_)
    have hu := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp hz.symm
    obtain ⟨t,ht,ht'⟩ := (hf.and hu).exists
    exact (neg_pos.mpr ht).ne' ht'
  simpa only [Pi.neg_apply,integral_neg,neg_pos] using he

end
end HeatKernel.FirstFoot.CommonRay
