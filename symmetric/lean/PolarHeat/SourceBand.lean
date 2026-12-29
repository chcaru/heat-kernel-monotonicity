/-
Mixed matrix coefficients on a translation orbit. Absolute sums are bounded by two heat traces.
-/
import PolarHeat.AbsoluteTrace

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} {x : V} {a b c t u : ℝ}

namespace Orbit
variable (A : Orbit V E) {s : Finset (V → ℂ)} {a : ∀ χ, A.jointSpace χ} {y : E}

omit [FiniteDimensional ℂ E] in
lemma split_norm (hy : ∑ χ ∈ s, (a χ : E) = y) :
    ∑ χ ∈ s, ‖(a χ : E)‖^2 = ‖y‖^2 := by
  have hz := A.value hy 0
  have hp : inner ℂ y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  simpa only [A.zero,hp,Complex.ofReal_re,inner_zero_right,cos_zero,mul_one] using hz.symm

lemma cross (hy : ∑ χ ∈ s, (a χ : E) = y) (z : E) :
    ∑ χ ∈ s, ‖inner ℂ z (a χ : E)‖ ≤ ‖z‖^2 + ‖y‖^2 := by
  classical
  obtain ⟨r,d,hz⟩ := A.split z
  have h (χ) : ‖inner ℂ z (a χ : E)‖ ≤
      (if χ ∈ r then ‖(d χ : E)‖^2 else 0) + ‖(a χ : E)‖^2 := by
    rw [← hz,sum_inner]
    split_ifs with hχ
    · rw [sum_eq_single_of_mem χ hχ (fun i _ hi => A.orthogonal hi _ _)]
      exact (norm_inner_le_norm ..).trans (by nlinarith [sq_nonneg (‖(d χ : E)‖ - ‖(a χ : E)‖)])
    · rw [sum_eq_zero (fun i hi => A.orthogonal (ne_of_mem_of_not_mem hi hχ) _ _),norm_zero]
      positivity
  refine (sum_le_sum (fun χ _ => h χ)).trans ?_
  rw [sum_add_distrib,A.split_norm hy,← A.split_norm hz,← sum_filter]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg
    (fun χ hχ => (mem_filter.mp hχ).2) (fun _ _ _ => sq_nonneg _)) _
end Orbit

namespace Resolution
variable {X : Type} {K : ℝ → X → X → ℝ}
    {H : ι → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, FiniteDimensional ℂ (H i)] (D : Resolution K H) {o : X} {f : V → X}

omit [∀ i, FiniteDimensional ℂ (H i)] in
lemma heat_trace (ht : 0 < t) (z : X) :
    HasSum (fun i => ‖D.ev i z‖^2 * exp (-D.rate i*t)) (K t z z) := by
  have he (i : ι) : inner ℂ (D.ev i z) (D.ev i z) = ((‖D.ev i z‖^2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simpa only [he,Complex.ofReal_re] using D.expansion t ht z z

theorem sources (h : D.Motion o f) :
    ∃ (J : Type) (S : X → Spectrum V J), ∀ t, 0 < t → ∀ z,
      (∀ x, (S z).profile t x = K t z (f x)) ∧
      (S z).envelope t ≤ K t z z + K t o o := by
  choose A he hf using h
  choose s a hy using fun i => (A i).split (D.ev i o)
  let J := (i : ι) × ↥(s i)
  let w (p : J) := (A p.1).frequency (a p.1 p.2)
  let c (z : X) (p : J) := inner ℂ (D.ev p.1 z) (a p.1 p.2 : H p.1)
  let r (p : J) := D.rate p.1
  have hfin (b) : {p | r p ≤ b}.Finite := by
    have hh := (D.finite b).biUnion (t := fun i =>
      Set.range (fun j : s i => (⟨i,j⟩ : J))) (fun _ _ => Set.finite_range _)
    exact hh.subset fun p hp => Set.mem_iUnion₂.mpr ⟨p.1,hp,p.2,rfl⟩
  have hen (t) (ht : 0 < t) (z : X) :
      Summable (fun p => ‖c z p‖ * exp (-r p * t)) ∧
      ∑' p, ‖c z p‖ * exp (-r p * t) ≤ K t z z + K t o o := by
    let M (p : J) := ‖c z p‖ * exp (-r p*t)
    have hs := (D.heat_trace ht z).add (D.heat_trace ht o)
    have hb (i) : ∑' j : s i, M ⟨i,j⟩ ≤
        ‖D.ev i z‖^2 * exp (-D.rate i*t) + ‖D.ev i o‖^2 * exp (-D.rate i*t) := by
      simp only [M,c,r,tsum_fintype,← sum_mul,← add_mul]
      rw [sum_coe_sort (s i) (fun χ => ‖inner ℂ (D.ev i z) (a i χ : H i)‖)]
      exact mul_le_mul_of_nonneg_right ((A i).cross (hy i) _) (exp_pos _).le
    have hp (p) : 0 ≤ M p := mul_nonneg (norm_nonneg _) (exp_pos _).le
    have h₁ := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => hp ⟨i,j⟩) hb hs.summable
    have h₂ : Summable M := (summable_sigma_of_nonneg hp).mpr
      ⟨fun i => (hasSum_fintype _).summable,h₁⟩
    exact ⟨h₂,h₂.tsum_sigma.le.trans ((h₁.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq)⟩
  let S (z : X) : Spectrum V J := ⟨r,w,c z,fun p =>
    (A p.1).freq_bound (D.nonneg p.1) (he p.1) (a p.1 p.2).property,
      hfin,fun t ht => (hen t ht z).1⟩
  refine ⟨J,S,fun t ht z => ⟨fun x => ?_,(hen t ht z).2⟩⟩
  rw [(S z).value ht,HeatSeries.value,
    (((S z).series x).summable t ht).tsum_sigma,← (D.expansion t ht z (f x)).tsum_eq]
  refine tsum_congr fun i => ?_
  change ∑' j : s i, (S z).mode x ⟨i,j⟩ * exp (-D.rate i * t) = _
  simp only [tsum_fintype,← sum_mul]
  congr 1
  rw [hf i x,← hy i,map_sum,inner_sum,Complex.re_sum]
  simp only [Spectrum.mode,S,c,w]
  rw [← sum_coe_sort (s i) (fun χ => (inner ℂ (D.ev i z)
    ((A i).U x (a i χ : H i))).re)]
  refine sum_congr rfl fun χ _ => ?_
  rw [(A i).character (a i χ.val).property,inner_smul_right,mul_comm]
end Resolution
end
end PolarHeat
