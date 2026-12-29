/-
Absolute spatial slope from positivity, an adjustable difference step and the half-time heat diagonal.
-/
import PolarHeat.FlatBandLaw

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ} {t : ℝ}

/-- The Hessian at any point, in any unit direction, costs at most the
heat diagonal at half the time times 2/t. -/
lemma Spectrum.Positive.curvature (h : D.Positive) (ht : 0 < t) (x v : V) (hv : ‖v‖ = 1) :
    |second (D.profile t) x v v| ≤ 2/t * D.profile (t/2) 0 := by
  let A := (D.step (0,v)).step (0,v)
  have hs := ((A.series x).summable _ ht).norm
  rw [D.mixed ht,Spectrum.value _ ht,Spectrum.value _ (half_pos ht),HeatSeries.value,
    HeatSeries.value,← Real.norm_eq_abs,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_
    (((D.series 0).summable _ (half_pos ht)).mul_left _))
  intro i
  change ‖((D.step (0,v)).step (0,v)).mode x i * exp (-D.rate i*t)‖ ≤
    2/t * (D.mode 0 i * exp (-D.rate i*(t/2)))
  have h₁ : ⟪D.freq i,v⟫^2 ≤ D.rate i := by
    refine le_trans ?_ (D.energy i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [hv,mul_one] using abs_real_inner_le_norm (D.freq i) v) _
  have h₂ : |D.mode x i| ≤ (D.coeff i).re := by
    rw [h.mode,abs_mul,abs_of_nonneg (h.nonneg _)]
    exact mul_le_of_le_one_right (h.nonneg _) (abs_cos_le_one _)
  rw [FlatLaw.diagonal_mode,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (exp_pos _),h.mode 0,inner_zero_right,cos_zero,mul_one]
  calc
    _ ≤ D.rate i * (D.coeff i).re * exp (-D.rate i*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (abs_nonneg _) (D.nonneg i)) (exp_pos _).le
    _ = (D.coeff i).re * (D.rate i * exp (-D.rate i*t)) := by ring
    _ ≤ (D.coeff i).re * (2/t * exp (-D.rate i*(t/2))) :=
      mul_le_mul_of_nonneg_left (D.decay ht i) (h.nonneg _)
    _ = _ := by ring

omit [FiniteDimensional ℝ V] in
lemma positive_step {f : V → ℝ} {M u : ℝ} (hf : ContDiff ℝ 2 f) (hp : ∀ y, 0 < f y)
    (hM : 0 ≤ M) (hb : ∀ y v, ‖v‖ = 1 → |second f y v v| ≤ M) (hu : 0 < u)
    (x v : V) (hv : ‖v‖ = 1) :
    -(f x/u + M*u) ≤ fderiv ℝ f x v := by
  let g := fun s : ℝ => x+s • v
  let p := fun s => fderiv ℝ f (g s) v
  have dg (s : ℝ) : HasDerivAt g v s := by
    simpa only [g,one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have df (s) : HasDerivAt (f ∘ g) (p s) s :=
    (hf.differentiable (by norm_num) (g s)).hasFDerivAt.comp_hasDerivAt _ (dg _)
  have dp (s) : HasDerivAt p (second f (g s) v v) s := by
    have he := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      (g s)).hasFDerivAt
    simpa only [p,Function.comp_def,map_zero,add_zero,second] using!
      (he.comp_hasDerivAt s (dg s)).clm_apply (hasDerivAt_const s v)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope _ _ hu
    (continuous_iff_continuousAt.mpr (fun s => (df s).continuousAt)).continuousOn
      (fun s _ => df s)
  have h := (convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (dp s).hasDerivWithinAt) (C := M)
    (fun s _ => by rw [Real.norm_eq_abs];exact hb _ _ hv)
    (Set.left_mem_Icc.mpr hu.le) (Set.Ioo_subset_Icc_self ha)
  have h₀ : g 0 = x := by simp [g]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos ha.1] at h
  rw [Function.comp_apply,Function.comp_apply,h₀,sub_zero,sub_div] at he
  have hh : p 0 = fderiv ℝ f x v := by unfold p;rw [h₀]
  linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left ha.2.le hM,div_pos (hp (g u)) hu]

omit [FiniteDimensional ℝ V] in
lemma positive_gradient {f : V → ℝ} {M u : ℝ} (hf : ContDiff ℝ 2 f) (hp : ∀ y, 0 < f y)
    (hM : 0 ≤ M) (hb : ∀ y v, ‖v‖ = 1 → |second f y v v| ≤ M) (hu : 0 < u) (x : V) :
    ‖fderiv ℝ f x‖ ≤ f x/u + M*u := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact add_nonneg (div_pos (hp x) hu).le (mul_nonneg hM hu.le)
  intro v hv
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨positive_step hf hp hM hb hu _ _ hv,?_⟩
  have h := positive_step hf hp hM hb hu x (-v) (by simpa)
  rwa [map_neg,neg_le_neg_iff] at h
end
end PolarHeat
