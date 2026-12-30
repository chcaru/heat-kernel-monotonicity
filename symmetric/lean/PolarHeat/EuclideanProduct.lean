/-
The square-sum product metric and minimizing segments with simultaneously affine parameters.
-/
import PolarHeat.ProductContraction

open Filter Set Metric Function Finset Real
open scoped Topology

namespace PolarHeat
noncomputable section

namespace MetricProduct
variable {ι : Type} [Fintype ι] {A B : ι → Type} [∀ i, MetricSpace (A i)]
    [∀ i, MetricSpace (B i)] {X : Type} [MetricSpace X]

theorem square (a b : PiLp 2 A) : dist a b ^ 2 = ∑ i, dist (a i) (b i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2:ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _))

def product (A : ι → Type) [∀ i, MetricSpace (A i)] : MetricProduct (PiLp 2 A) A :=
  ⟨(PiLp.homeomorph 2 A).toEquiv,square⟩

theorem joined (h : ∀ i, PolarHeat.Joined (A i)) : PolarHeat.Joined (PiLp 2 A) := by
  intro x y
  choose g hg ha hb using fun i => h i (x i) (y i)
  let f := fun t => WithLp.toLp 2 (fun i => g i t)
  have hx : f 0 = x := by ext i; exact ha i
  have hy : f 1 = y := by ext i; exact hb i
  refine ⟨f,?_,hx,hy⟩
  intro t ht u hu
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [square,mul_pow,square,mul_sum]
  exact sum_congr rfl fun i _ => by
    change dist (g i t) (g i u) ^ 2 = |t-u| ^ 2 * dist (g i 0) (g i 1) ^ 2
    rw [hg i t ht u hu,mul_pow]

end MetricProduct
end
end PolarHeat
