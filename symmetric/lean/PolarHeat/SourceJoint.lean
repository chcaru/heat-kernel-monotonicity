/-
Joint continuity of the derivative in path parameter and source, by uniform convergence of difference quotients.
-/
import PolarHeat.SourceDecay

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

variable {X : Type} [MetricSpace X] [CompactSpace X] {K : ℝ → X → X → ℝ}
  {f : V → X} {o : X}

namespace Spectrum
variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] [NormedAddCommGroup V] [CompactSpace X] in
lemma joint_limit {F G H : ℝ → X → ℝ} (B : ℝ)
    (hf : Continuous (fun p : ℝ × X => F p.1 p.2))
    (df : ∀ s z, HasDerivAt (F · z) (G s z) s)
    (dg : ∀ s z, HasDerivAt (G · z) (H s z) s)
    (hh : ∀ s z, |H s z| ≤ B) :
    Continuous (fun p : ℝ × X => G p.1 p.2) := by
  let Q (u : ℝ) (p : ℝ × X) := (F (p.1+u) p.2 - F p.1 p.2)/u
  have he : TendstoUniformly Q (fun p => G p.1 p.2) (𝓝[>] (0:ℝ)) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have ht : Tendsto (fun u => B*u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero,id] using!
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul B
    filter_upwards [ht.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with u hu hp p
    change 0 < u at hp
    have hpos : p.1 < p.1+u := lt_add_of_pos_right _ hp
    obtain ⟨d,hd,h⟩ := exists_hasDerivAt_eq_slope _ _ hpos
      (continuous_iff_continuousAt.mpr (fun s => (df s p.2).continuousAt)).continuousOn
      (fun s _ => df s p.2)
    rw [add_sub_cancel_left] at h
    have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (dg s p.2).hasDerivWithinAt) (C := B)
      (fun s _ => by rw [Real.norm_eq_abs];exact hh s p.2)
      (Set.left_mem_Icc.mpr hpos.le) (Set.Ioo_subset_Icc_self hd)
    change dist (G p.1 p.2) ((F (p.1+u) p.2 - F p.1 p.2)/u) < ε
    rw [← h,dist_comm,dist_eq_norm]
    rw [Real.norm_eq_abs (d-p.1),abs_of_pos (sub_pos.mpr hd.1)] at hm
    exact hm.trans_lt ((mul_le_mul_of_nonneg_left (show d-p.1 ≤ u by linarith [hd.2])
      ((abs_nonneg _).trans (hh d p.2))).trans_lt hu)
  refine he.continuous (Eventually.frequently (Eventually.of_forall fun u => ?_))
  exact ((hf.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hf).div_const u

lemma source_joint (S : X → Spectrum V ι) (hf : Continuous f)
    (h : ∀ t, 0 < t → ∀ z, (∀ y, (S z).profile t y = K t z (f y)) ∧
      (S z).envelope t ≤ K t z z + K t o o)
    (hj : ∀ t, 0 < t → Continuous (fun p : X × X => K t p.1 p.2))
    (x v : V) (ht : 0 < t) :
    Continuous (fun p : ℝ × X => ((S p.2).step (0,v)).profile t (x+p.1 • v)) := by
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image
    (((hj _ (half_pos (half_pos ht))).comp (continuous_id.prodMk continuous_id)).continuousOn)
  refine joint_limit (((1+2/t)*‖v‖) * (((1+2/(t/2))*‖v‖) * (B+B)))
    (F := fun s z => (S z).profile t (x+s • v))
    (H := fun s z => (((S z).step (0,v)).step (0,v)).profile t (x+s • v)) ?_
    (fun s z => (S z).along v t ht x s)
    (fun s z => ((S z).step (0,v)).along v t ht x s) ?_
  · simp only [fun z => (h _ ht z).1]
    exact (hj _ ht).comp (continuous_snd.prodMk
      (hf.comp (continuous_const.add (continuous_fst.smul continuous_const))))
  intro s z
  refine ((((S z).step (0,v)).step (0,v)).below_trace ht _).trans
    ((((S z).step (0,v)).envelope_step ht _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine ((S z).envelope_step (half_pos ht) v).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (h _ (half_pos (half_pos ht)) z).2.trans (add_le_add
    (hB ⟨z,Set.mem_univ _,rfl⟩) (hB ⟨o,Set.mem_univ _,rfl⟩))
end Spectrum
end
end PolarHeat
