/-
Commutation with products of point symmetries forces coordinate independence even for repeated isometric factors.
-/
import PolarHeat.IndependentTransvections
import PolarHeat.EuclideanProduct
import PolarHeat.TransvectionNormalizer

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

variable (h : ∀ i, PointReflections (T i)) (j : ∀ i, PolarHeat.Joined (B i))
    {f : PiLp 2 B ≃ᵢ PiLp 2 B}
    (hf : ∀ e ∈ transvections (product T), ∀ x, e (f x) = f (e x))

include h j hf in
theorem separate (i : ι) (x y : PiLp 2 B) (a : x i = y i) : f x i = f y i := by
  obtain ⟨γ,hγ,rfl,rfl⟩ := MetricProduct.joined j x y
  have hi : γ (1/2) i = γ 0 i := by
    have e := (MetricProduct.product B).project hγ i
    change Segment (fun t => γ t i) at e
    have d := e (1/2) (by constructor <;> norm_num) 0 (by simp)
    dsimp only at d
    rw [a,dist_self,mul_zero] at d
    exact (dist_eq_zero.mp d).trans a.symm
  let e := product T (γ (1/2)) * product T (γ 0)
  have he : e ∈ transvections (product T) := Subgroup.subset_closure ⟨_,_,rfl⟩
  have u := assembled h
  have eq : e (γ 0) = γ 1 := by
    unfold e
    rw [IsometryEquiv.mul_apply,u.fix,u.midpoint hγ]
  have v := hf e he (γ 0)
  rw [eq] at v
  rw [← v]
  change _ = T i (γ (1/2) i) (T i (γ 0 i) (f (γ 0) i))
  rw [hi,(h i).twice]

lemma dist_one {i : ι} (x y : PiLp 2 B) (a : ∀ r, r ≠ i → x r = y r) :
    dist x y = dist (x i) (y i) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [MetricProduct.square,Finset.sum_eq_single i]
  · intro r _ hr
    simp only [a r hr,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  simp

end PointReflections

end
end PolarHeat.Riemann
