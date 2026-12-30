/-
Verify the full metric point symmetry identities for the product.
-/
import PolarHeat.CoordinateReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

theorem assembled (h : ∀ i, PointReflections (T i)) :
    PointReflections (product T) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun y => ?_,?_,?_⟩
  · ext i; exact (h i).fix (x i)
  · ext i; exact (h i).twice (x i) (y i)
  · have he := continuous_pi (fun i => ((h i).varies (y i)).comp
        (PiLp.continuous_apply 2 B i))
    exact (PiLp.homeomorph 2 B).symm.continuous.comp he
  · choose r hr he using fun i => (h i).local_reverse
    have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d < r i := by
      rw [eventually_all]
      exact fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i))
    obtain ⟨d,hd,hs⟩ := (Eventually.and eventually_mem_nhdsWithin hu).exists
    refine ⟨d,hd,fun x y hxy => ?_⟩
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [MetricProduct.square,mul_pow,MetricProduct.square,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [product_apply,he i _ _ ((PiLp.dist_apply_le x y i).trans_lt
        (hxy.trans (hs i))),mul_pow]
  intro γ hγ
  ext i
  exact (h i).midpoint ((MetricProduct.product B).project hγ i)

end PointReflections
end
end PolarHeat.Riemann
