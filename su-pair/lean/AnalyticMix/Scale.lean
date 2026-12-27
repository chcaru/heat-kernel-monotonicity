/-
The diagonal density is globally comparable on the first unit of
time to t raised to minus half the dimension of the group.
-/
import CommonRay.Measure
import SmallRanks.Strict

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

theorem positive_bounds {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto f (𝓝[>] 0) (𝓝 L)) (hp : ∀ t : ℝ, 0 < t → 0 < f t)
    (hc : ContinuousOn f (Set.Ioi 0)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, A ≤ f t ∧ f t ≤ B := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (Ioo_mem_nhds (half_lt_self hL) (lt_add_one L)))
  have h1 : 0 < min a 1 := lt_min ha zero_lt_one
  have hu := hc.mono (show Set.Icc (min a 1) 1 ⊆ Set.Ioi 0 from fun _ ht => h1.trans_le ht.1)
  have hs : (Set.Icc (min a 1) 1).Nonempty := ⟨1,Set.right_mem_Icc.mpr (min_le_right _ _)⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hs hu
  obtain ⟨y,hy,hM⟩ := isCompact_Icc.exists_isMaxOn hs hu
  refine ⟨min (L/2) (f x),max (L+1) (f y),lt_min (half_pos hL) (hp x (h1.trans_le hx.1)),
    (hp y (h1.trans_le hy.1)).trans_le (le_max_right _ _),fun t ht => ?_⟩
  rcases lt_or_ge t a with ht'|ht'
  · obtain ⟨hl,hr⟩ := he ⟨ht.1,ht'⟩
    exact ⟨min_le_of_left_le hl.le,le_max_of_le_left hr.le⟩
  have hh : t ∈ Set.Icc (min a 1) 1 := ⟨(min_le_left _ _).trans ht',ht.2.le⟩
  exact ⟨min_le_of_right_le (hm hh),le_max_of_le_right (hM hh)⟩

def exponent (n : ℕ) := ((n^2-1:ℕ):ℝ)/2

def singularity (n : ℕ) (t : ℝ) := t ^ (-exponent n)

theorem scale_cancel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    singularity n t * (√t)^(n^2-1) = 1 := by
  rw [singularity,exponent,rpow_neg ht.le,sqrt_eq_rpow,← rpow_mul_natCast ht.le,
    one_div,inv_mul_eq_div,mul_comm (2:ℝ)⁻¹]
  simp only [← div_eq_mul_inv]
  exact div_self (rpow_pos_of_pos ht _).ne'

theorem diagonal_bounds (hn : 2 ≤ n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1,
      A * singularity n t ≤ density t (1:SU n) ∧ density t (1:SU n) ≤ B * singularity n t := by
  have hp : 0 < n := by omega
  have hc : ContinuousOn (fun t => density t (1:SU n)) (Set.Ioi 0) :=
    (kernel_bounds hn).joint.comp (f := fun t => (t,(1:SU n)))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,Set.mem_univ _⟩)
  obtain ⟨A,B,hA,hB,he⟩ := positive_bounds (leading_pos hp) (diagonal_limit hp)
    (fun t ht => mul_pos (pow_pos (Real.sqrt_pos_of_pos ht) _) (density_pos hp ht _))
    ((continuous_sqrt.pow _).continuousOn.mul hc)
  refine ⟨A,B,hA,hB,fun t ht => ?_⟩
  have h0 : 0 ≤ singularity n t := (rpow_pos_of_pos ht.1 _).le
  have hl := mul_le_mul_of_nonneg_right (he t ht).1 h0
  have hu := mul_le_mul_of_nonneg_right (he t ht).2 h0
  have hh : (√t)^(n^2-1) * density t (1:SU n) * singularity n t = density t (1:SU n) := by
    rw [mul_comm _ (singularity n t),← mul_assoc,scale_cancel n ht.1,one_mul]
  rw [hh] at hl hu
  exact ⟨hl,hu⟩

end
end HeatKernel.FirstFoot.AnalyticMix
