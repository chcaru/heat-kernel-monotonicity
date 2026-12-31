/-
Balls in a geodesic metric space are path connected, giving local path connectedness for universal lifting.
-/
import PolarHeat.PointedUniversal

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

lemma joined_local (h : PolarHeat.Joined A) : LocallyPathConnectedSpace A := by
  refine LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
    (fun x r hr => ⟨x,mem_ball_self hr,?_⟩)
  intro y hy
  obtain ⟨γ,a,rfl,rfl⟩ := h x y
  have hc : ContinuousOn γ (Icc (0:ℝ) 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist (γ 0) (γ 1),dist_nonneg⟩) ?_).continuousOn
    intro s hs t ht
    rw [a _ hs _ ht,Real.dist_eq,mul_comm]
    exact le_rfl
  refine ⟨⟨⟨fun t => γ t,hc.restrict⟩,rfl,rfl⟩,fun t => ?_⟩
  change dist (γ t) (γ 0) < r
  rw [a _ t.property _ (by simp),sub_zero,abs_of_nonneg t.property.1,dist_comm]
  exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt hy

lemma onto_factors {Y : Type} [TopologicalSpace Y] [CompactSpace X]
    (c : LocalCover p) {g : A → Y} (hg : Continuous g) (hs : Surjective g)
    (hu : ∀ a b, p b = p a → g b = g a) : CompactSpace Y := by
  choose u e using c.1
  have hv : (g ∘ u) ∘ p = g := funext fun x => hu _ _ (e _)
  have hq := c.2.1.isOpenMap.isQuotientMap c.2.1.continuous c.1
  have hd : Continuous (g ∘ u) := hq.continuous_iff.mpr (by rw [hv]; exact hg)
  apply Function.Surjective.compactSpace hd
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨p x,congrFun hv _⟩
end
end PolarHeat.Riemann
