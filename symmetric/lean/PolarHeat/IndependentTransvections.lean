/-
Every factor transvection acts independently on the product.
-/
import PolarHeat.ProductMirrors

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

variable (h : ∀ i, PointReflections (T i)) (o : ∀ i, B i)

include h o in
theorem independent (i : ι) (e : B i ≃ᵢ B i) (he : e ∈ transvections (T i)) :
    ∃ g ∈ transvections (product T),
      (∀ x, g x i = e (x i)) ∧ (∀ j, j ≠ i → ∀ x, g x j = x j) := by
  classical
  induction he using Subgroup.closure_induction with
  | mem e he =>
    obtain ⟨a,b,rfl⟩ := he
    let x := WithLp.toLp 2 (Function.update o i a)
    let y := WithLp.toLp 2 (Function.update o i b)
    refine ⟨_,Subgroup.subset_closure ⟨x,y,rfl⟩,fun z => ?_,fun j hj z => ?_⟩
    · simp only [IsometryEquiv.mul_apply,product_apply,x,y,update_self]
    simp only [IsometryEquiv.mul_apply,product_apply,x,y,
      update_of_ne hj]
    exact (h j).twice _ _
  | one => exact ⟨1,Subgroup.one_mem _,fun _ => rfl,fun _ _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,fa,fb⟩ := ha
    obtain ⟨g,hg,ga,gb⟩ := hb
    refine ⟨_,Subgroup.mul_mem _ hf hg,fun x => ?_,fun j hj x => ?_⟩
    · rw [IsometryEquiv.mul_apply,fa,ga,IsometryEquiv.mul_apply]
    rw [IsometryEquiv.mul_apply,fb _ hj,gb _ hj]
  | inv a _ ha =>
    obtain ⟨f,hf,fa,fb⟩ := ha
    refine ⟨_,Subgroup.inv_mem _ hf,fun x => ?_,fun j hj x => ?_⟩
    · apply a.injective
      rw [← fa,IsometryEquiv.apply_inv_self,IsometryEquiv.apply_inv_self]
    simpa only [IsometryEquiv.apply_inv_self] using (fb j hj (f⁻¹ x)).symm

end PointReflections
end
end PolarHeat.Riemann
