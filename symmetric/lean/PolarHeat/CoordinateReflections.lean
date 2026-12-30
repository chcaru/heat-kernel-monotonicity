/-
Point reflections on a square-sum product act independently in every factor.
-/
import PolarHeat.GlobalReflection
import PolarHeat.ProductCovering

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

def combine (e : ∀ i, B i ≃ᵢ B i) : PiLp 2 B ≃ᵢ PiLp 2 B where
  toFun x := WithLp.toLp 2 fun i => e i (x i)
  invFun y := WithLp.toLp 2 fun i => (e i).symm (y i)
  left_inv x := by ext i; exact (e i).symm_apply_apply (x i)
  right_inv x := by ext i; exact (e i).apply_symm_apply (x i)
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [MetricProduct.square,MetricProduct.square]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ((e i).dist_eq _ _)

@[simp] lemma combine_apply (e : ∀ i, B i ≃ᵢ B i) (x : PiLp 2 B) (i : ι) :
    combine e x i = e i (x i) := rfl

def product (T : ∀ i, B i → B i ≃ᵢ B i) (x : PiLp 2 B) : PiLp 2 B ≃ᵢ PiLp 2 B :=
  combine (fun i => T i (x i))

@[simp] lemma product_apply (x y : PiLp 2 B) (i : ι) :
    product T x y i = T i (x i) (y i) := rfl

end PointReflections
end
end PolarHeat.Riemann
