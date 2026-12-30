/-
A point fixed under the product connected isotropy is fixed separately under every connected stabilizer.
-/
import PolarHeat.SingleIsotropy

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i}

variable (h : ∀ i, PointReflections (T i)) (x : PiLp 2 B) (i : ι)

include h
theorem fixed_component (y : PiLp 2 B)
    (hf : ∀ u ∈ connectedIsotropy (product T) x, u y = y) :
    ∀ v ∈ connectedIsotropy (T i) (x i), v (y i) = y i := by
  classical
  let A := connectedIsotropy (T i) (x i)
  let C := {v | ∃ e ∈ transvections (product T), e x = x ∧ v = (e : PiLp 2 B → PiLp 2 B)}
  have hc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hs : extend i '' A ⊆ C := by
    rintro _ ⟨v,hv,rfl⟩
    have hu : A ⊆ {f | ∃ e ∈ transvections (T i), e (x i) = x i ∧ f = (e : B i → B i)} :=
      connectedComponentIn_subset _ _
    obtain ⟨e,he,hx,rfl⟩ := hu hv
    exact lift_stabilizer h x i he hx
  have hi : id ∈ extend i '' A := by
    refine ⟨id,mem_connectedComponentIn ⟨1,Subgroup.one_mem _,rfl,rfl⟩,?_⟩
    funext z
    simp [extend]
  have hu := (hc.image _ (cont_extend i).continuousOn).subset_connectedComponentIn hi hs
  intro v hv
  have he := hf _ (hu ⟨v,hv,rfl⟩)
  simpa [extend] using congrArg (fun z : PiLp 2 B => z i) he

end PointReflections
end
end PolarHeat.Riemann
