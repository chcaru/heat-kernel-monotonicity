/-
Bounds for the diagonal normalization obtained from the probability kernel and the resolution.
-/
import PolarHeat.MidpointScale
import PolarHeat.LaplaceData
import PolarHeat.DiagonalPeak

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]

namespace Bridge

variable {σ : ℝ → ℝ} {c : ℝ → X}

def diagWeight (K : ℝ → X → X → ℝ) (a : X) (t : ℝ) := (K t a a)⁻¹

attribute [local instance] LaplaceData.normed LaplaceData.hilbert LaplaceData.finite

lemma diag_bound (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X) (ht : 0 < t)
    (x y z : X) : K t x y ≤ K t z z := by
  have hd (a : X) : K t a a = K t z z := by
    obtain ⟨m,_,hm⟩ := half_point S j z a
    have h : K t (S.flip m z) (S.flip m z) = K t z z :=
      (p.canonical S j).invariant (S.reflection j m) _ ht _ _
    rwa [hm] at h
  rw [← hd x]
  by_cases h : x = y
  · rw [h]
  exact ((p.source S j).peak p.resolution ht ((hd y).trans (hd x).symm) h).le

lemma diag_one (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X)
    (ht : 0 < t) (x : X) : 1 ≤ K t x x := by
  have h : Continuous (K t x) := (p.kernel.joint _ ht).comp
    (continuous_const.prodMk continuous_id)
  have hi := integral_mono (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := μ)) (integrable_const (K t x x)) (fun y => diag_bound p S j ht x y x)
  simpa only [p.kernel.unit _ ht,integral_const,probReal_univ,one_smul] using hi

lemma diag_half (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X)
    (ht : 0 < t) (x : X) : K t x x ≤ K (t/2) x x := by
  have h := half_pos ht
  have h₁ : Continuous (K (t/2) x) := (p.kernel.joint _ h).comp
    (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (fun z => K (t/2) z x) := (p.kernel.joint _ h).comp
    (continuous_id.prodMk continuous_const)
  have hi := integral_mono ((h₁.mul h₂).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := μ))
    ((h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const
      (K (t/2) x x)) (fun y => mul_le_mul_of_nonneg_left
        (diag_bound p S j h y x x) (p.kernel.pos _ h x y).le)
  simp only [Pi.mul_apply,← p.kernel.law _ h _ h,add_halves,integral_mul_const,
    p.kernel.unit _ h,one_mul] at hi
  exact hi

lemma weight_size (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X)
    (ht : 0 < t) (x : X) : 0 < diagWeight K x t ∧ |diagWeight K x t| ≤ 1 := by
  have h := inv_pos.mpr (p.kernel.pos _ ht x x)
  exact ⟨h,by rw [diagWeight,abs_of_pos h]; exact inv_le_one_of_one_le₀ (diag_one p S j ht x)⟩

end Bridge
end
end PolarHeat
