/-
Fold an even integrable function on the line onto a half period.
Both integrability and the value of the integral are preserved, with
a factor two from reflection.
-/
import FirstFoot.Periodize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped ENNReal

theorem integrable_series {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable ι] {f : ι → Ω → ℝ} (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ t, ‖f i t‖ ∂μ) :
    Integrable (fun t => ∑' i, f i t) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).aestronglyMeasurable),?_⟩
  rw [hasFiniteIntegral_def]
  refine lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)) ?_
  rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun t => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

variable {T : ℝ} {f : ℝ → ℝ}

private def tile (T : ℝ) (j : ℤ) := Set.Ioc (-T+j*(2*T)) (T+j*(2*T))

private theorem tile_pos (T : ℝ) (j : ℤ) (t : ℝ) :
    t ∈ tile T j ↔ t+(-j) • (2*T) ∈ Set.Ioc (-T) (-T+2*T) := by
  simp only [tile, Set.mem_Ioc,zsmul_eq_mul,Int.cast_neg]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private theorem tiles (ht : 0 < T) :
    (⋃ j, tile T j) = Set.univ ∧ Pairwise (Function.onFun Disjoint (tile T)) := by
  have h (t : ℝ) := existsUnique_add_zsmul_mem_Ioc (show 0 < 2*T by positivity) t (-T)
  constructor
  · exact Set.eq_univ_of_forall fun t => by
      obtain ⟨j,hj⟩ := (h t).exists
      refine Set.mem_iUnion.mpr ⟨-j,(tile_pos T _ _).mpr ?_⟩
      rwa [neg_neg]
  · intro i j hij
    exact Set.disjoint_left.mpr fun t hi hj =>
      hij (neg_injective ((h t).unique ((tile_pos T i t).mp hi) ((tile_pos T j t).mp hj)))

theorem line_sum (ht : 0 < T) (hf : Integrable f) :
    HasSum (fun j : ℤ => ∫ t in Set.Ioc (-T) T, f (t+j*(2*T))) (∫ t, f t) := by
  obtain ⟨hu,hd⟩ := tiles ht
  have h := hasSum_integral_iUnion (fun j => measurableSet_Ioc) hd hf.integrableOn
  unfold tile at hu
  rw [hu,setIntegral_univ] at h
  refine h.congr_fun fun j => ?_
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith)]

theorem fold_line (ht : 0 < T) (hf : Integrable f) :
    IntegrableOn (wrapped T f) (Set.Ioc (-T) T) ∧
    (∫ t in Set.Ioc (-T) T, wrapped T f t) = ∫ t, f t := by
  have hi (j : ℤ) : IntegrableOn (fun t => f (t+j*(2*T))) (Set.Ioc (-T) T) :=
    ((measurePreserving_add_right volume (j*(2*T))).integrable_comp_of_integrable hf).integrableOn
  have hs := (line_sum ht hf.norm).summable
  exact ⟨integrable_series hi hs,
    (hasSum_integral_of_summable_integral_norm hi hs).unique (line_sum ht hf)⟩

theorem fold_half (ht : 0 < T) (hf : Integrable f) (he : ∀ t, f (-t) = f t) :
    IntegrableOn (wrapped T f) (Set.Ioc 0 T) ∧
    2*(∫ t in Set.Ioc 0 T, wrapped T f t) = ∫ t, f t := by
  obtain ⟨hi,hs⟩ := fold_line ht hf
  have h0 : -T ≤ (0:ℝ) := by linarith
  have ha := hi.mono_set (Set.Ioc_subset_Ioc le_rfl ht.le)
  have hb := hi.mono_set (Set.Ioc_subset_Ioc h0 le_rfl)
  have he' : (fun z => wrapped T f (-z)) = wrapped T f := by
    funext z
    unfold wrapped
    rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => f (-z+j*(2*T)))]
    refine tsum_congr fun j => ?_
    change f (-z+↑(-j)*(2*T)) = _
    rw [Int.cast_neg,show -z + -(j:ℝ)*(2*T) = -(z+j*(2*T)) by ring,he]
  have h1 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := T) (wrapped T f)
  rw [he',neg_zero,intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le h0] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr ha)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hb)
  rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le (h0.trans ht.le),hs,← h1,← two_mul] at h2
  exact ⟨hb,h2⟩

end
end HeatKernel.FirstFoot
