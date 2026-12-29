/-
The averaged kernel propagates pulled-back data exactly, without a change of time.
-/
import PolarHeat.TraceVolume

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure A} [IsProbabilityMeasure μ]

variable [CompactSpace A] [Nonempty ι] {t s : ℝ}
    (k : Canonical K) (h : Walk.Invariant μ) (u : Walk.Kernel μ K)
include c k h u


lemma propagate (ht : 0 < t) (a : A) (f : X → ℝ) (hf : Continuous f) :
    (∫ z,c.trace K t (p a) z * f z ∂μ.map p) = ∫ y,K t a y * f (p y) ∂μ := by
  have hc : Continuous (c.trace K t (p a)) :=
    (c.joint k ht (u.joint _ ht)).comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (K t a) := (u.joint _ ht).comp (continuous_const.prodMk continuous_id)
  have hi (i : ι) : Continuous (fun y => K t a (U i y) * f (p y)) :=
    (hj.comp (U i).continuous).mul (hf.comp c.continuous)
  rw [c.integral (f := fun z => c.trace K t (p a) z * f z) (hc.mul hf)]
  simp only [c.value k ht,mul_assoc,sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => Walk.int (hi i) μ)]
  have he (i : ι) : (∫ y,K t a (U i y) * f (p y) ∂μ) = ∫ y,K t a y * f (p y) ∂μ := by
    simpa only [c.preserve] using (h (U i)).integral_comp
      (U i).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y => K t a y * f (p y))
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (card_pos (ι := ι)).ne' _

theorem kernel : Walk.Kernel (μ.map p) (c.trace K) where
  pos t ht a b := by
    exact mul_pos (inv_pos.mpr card_pos) (sum_pos (fun _ _ => u.pos t ht _ _) univ_nonempty)
  joint t ht := c.joint k ht (u.joint _ ht)
  unit t ht a := by
    obtain ⟨a,rfl⟩ := c.onto a
    simpa only [mul_one,u.unit t ht] using c.propagate k h u ht a (fun _ => 1) continuous_const
  law t ht s hs a b := by
    obtain ⟨a,rfl⟩ := c.onto a
    obtain ⟨b,rfl⟩ := c.onto b
    have hc : Continuous (fun x => c.trace K s x (p b)) :=
      (c.joint k hs (u.joint _ hs)).comp (continuous_id.prodMk continuous_const)
    rw [c.propagate k h u ht a _ hc,c.value k (add_pos ht hs)]
    have hi (i : ι) : Continuous (fun y => K t a y * K s y (U i b)) :=
      ((u.joint _ ht).comp (continuous_const.prodMk continuous_id)).mul
        ((u.joint _ hs).comp (continuous_id.prodMk continuous_const))
    simp only [c.value k hs,u.law _ ht _ hs]
    conv_rhs => enter [2,x];rw [mul_left_comm,mul_sum]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => Walk.int (hi i) μ)]

end FiniteCover
end
end PolarHeat
