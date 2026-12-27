/-
The sign of the first moment restricted to total zero. The sine
transform of the first law is negative. The symmetric partner has
positive sine transform after multiplication by the integer label.
-/
import FirstFoot.SineSeries
import FirstFoot.Convolution

open Finset Real Filter MeasureTheory
open scoped Topology Interval

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def oddPart (p : IntegerLaw) := Sine.series p.mass
def labelMass (p : IntegerLaw) (i : ℤ) := (i:ℝ)*p.mass i
def labelSine (p : IntegerLaw) := Sine.series p.labelMass

/-- Unnormalized contribution to the first moment on the event of
a zero total for two independent laws. -/
def restricted (p q : IntegerLaw) : ℝ := ∑' i : ℤ, p.labelMass i * q.mass (-i)

variable (p q : IntegerLaw)

theorem restricted_sum : HasSum (fun i => p.labelMass i * q.mass (-i)) (p.restricted q) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded p.integrable.abs fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (q.positive _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (q.le_one _)

def Symmetric (p : IntegerLaw) := ∀ i, p.mass (-i) = p.mass i

theorem pairing (hq : q.Symmetric) :
    Sine.integrate (fun θ => p.oddPart θ * q.labelSine θ) = π * p.restricted q := by
  have he (i : ℤ) : q.labelMass (-i) = -q.labelMass i := by
    rw [labelMass,labelMass,hq,Int.cast_neg,neg_mul]
  have h := Sine.against p.probability.summable (Sine.sum_cont (f := q.labelMass) q.integrable)
  refine h.unique (((p.restricted_sum q).mul_left π).congr_fun fun i => ?_)
  rw [Sine.project (f := q.labelMass) q.integrable he i,hq,labelMass,labelMass]
  ring

theorem sign_symmetric (hq : q.Symmetric)
    (hp : ∀ θ ∈ Set.Ioo 0 π, p.oddPart θ < 0)
    (hs : ∀ θ ∈ Set.Ioo 0 π, 0 < q.labelSine θ) : p.restricted q < 0 := by
  let f := fun θ => -(p.oddPart θ * q.labelSine θ)
  have hc : Continuous f := ((Sine.sum_cont p.probability.summable).mul
    (Sine.sum_cont (f := q.labelMass) q.integrable)).neg
  have hi : IntegrableOn f (Set.Ioo 0 π) := hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hpos (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 π) : 0 < f θ :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (hp θ hθ) (hs θ hθ))
  have ht : 0 < Sine.integrate f := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hi).mpr
    · refine lt_of_lt_of_le ?_ (measure_mono (show Set.Ioo 0 π ⊆ Function.support f
        from fun θ hθ => (hpos θ hθ).ne'))
      rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_self]
      exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr pi_pos))
    exact (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => (hpos θ hθ).le
  have he : Sine.integrate f = -(π*p.restricted q) := by
    rw [← p.pairing q hq]
    exact integral_neg _
  rw [he,neg_pos] at ht
  exact neg_of_mul_neg_right ht pi_pos.le

end IntegerLaw

end
end HeatKernel.FirstFoot
