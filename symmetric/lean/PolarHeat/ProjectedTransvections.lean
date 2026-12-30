/-
Every product transvection projects to a transvection of each factor.
-/
import PolarHeat.IndependentTransvections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

theorem projected {g : PiLp 2 B ≃ᵢ PiLp 2 B} (hg : g ∈ transvections (product T))
    (i : ι) : ∃ e ∈ transvections (T i), ∀ x, g x i = e (x i) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a,b,rfl⟩ := hg
    exact ⟨_,Subgroup.subset_closure ⟨a i,b i,rfl⟩,fun _ => rfl⟩
  | one => exact ⟨1,Subgroup.one_mem _,fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,fa⟩ := ha
    obtain ⟨g,hg,ga⟩ := hb
    refine ⟨_,Subgroup.mul_mem _ hf hg,fun x => ?_⟩
    rw [IsometryEquiv.mul_apply,fa,ga,IsometryEquiv.mul_apply]
  | inv a _ ha =>
    obtain ⟨f,hf,fa⟩ := ha
    refine ⟨_,Subgroup.inv_mem _ hf,fun x => ?_⟩
    apply f.injective
    rw [← fa,IsometryEquiv.apply_inv_self,IsometryEquiv.apply_inv_self]

end PointReflections
end
end PolarHeat.Riemann
