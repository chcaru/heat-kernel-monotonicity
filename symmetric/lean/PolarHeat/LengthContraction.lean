/-
Local contraction on a space joined by minimizing segments gives global contraction, without compactness.
-/
import PolarHeat.PointReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

lemma short_of_local (j : PolarHeat.Joined A) {f : A → X} (hf : Continuous f)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ dist x y) (x y : A) :
    dist (f x) (f y) ≤ dist x y := by
  obtain ⟨γ,a,rfl,rfl⟩ := j x y
  let I := Icc (0:ℝ) 1
  let U := {t | dist (f (γ 0)) (f (γ t)) ≤ dist (γ 0) (γ t)}
  have hc : ContinuousOn γ I := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist (γ 0) (γ 1),dist_nonneg⟩) ?_).continuousOn
    intro s hs t ht
    rw [a _ hs _ ht,Real.dist_eq,mul_comm]
    exact le_rfl
  have he : IsClosed (U ∩ I) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le ((continuous_const.dist hf).comp_continuousOn hc)
      ((continuous_const.dist continuous_id).comp_continuousOn hc)
  apply he.Icc_subset_of_forall_mem_nhdsWithin (by simp [U]) _ (show (1:ℝ) ∈ I by simp [I])
  rintro s ⟨hs,h₀,h₁⟩
  have u : s ∈ I := ⟨h₀,h₁.le⟩
  have v : Icc s 1 ⊆ I := Icc_subset_Icc_left h₀
  have hg : Tendsto γ (𝓝[>] s) (𝓝 (γ s)) :=
    (hc s u).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT h₁) v))
  filter_upwards [hg.eventually (h _),Icc_mem_nhdsGT h₁] with t ht ht'
  exact (dist_triangle _ (f (γ s)) _).trans
    ((add_le_add hs ht).trans_eq (a.between u (v ht') ht'.1))
end
end PolarHeat.Riemann
