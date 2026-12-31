/-
The universal product of a compact symmetric quotient cannot have a noncompact CAT(0) factor without a line factor.
-/
import PolarHeat.GeodesicNeighborhood
import PolarHeat.DeckFactorIsometry
import PolarHeat.HadamardCenter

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

variable {r : PiLp 2 B → X}

include h j in
theorem splits_deck (c : LocalCover r) (p : PreservesFibers r (product T))
    (e : ∀ x, r (f x) = r x) (i : ι) (o : PiLp 2 B) :
    ∃ u : B i ≃ᵢ B i, (∀ x, f x i = u (x i)) ∧
      ∀ e ∈ transvections (T i), ∀ z, e (u z) = u (e z) := by
  haveI := (MetricProduct.joined j).connected
  exact factor h j (fun _ => (assembled h).centralizes c.2.1 p f.continuous e) o i

include h j in
theorem compact_factor [SimplyConnectedSpace (PiLp 2 B)] [CompactSpace X]
    (c : LocalCover r) (p : PreservesFibers r (product T)) (i : ι)
    (a : Hadamard.Comparison (B i)) (b : ¬ Hadamard.HasLineFactor (B i)) :
    CompactSpace (B i) := by
  classical
  haveI := joined_local (MetricProduct.joined j)
  refine onto_factors c (PiLp.continuous_apply 2 B i) ?_ ?_
  · intro y
    let o := Classical.arbitrary (PiLp 2 B)
    exact ⟨WithLp.toLp 2 (Function.update o.ofLp i y),by simp⟩
  intro x y hy
  obtain ⟨g,rfl,hg⟩ := c.homogeneous (MetricProduct.joined j) x y hy
  obtain ⟨u,hu,hu'⟩ := splits_deck h j c p hg i x
  exact (hu x).trans (congrArg (fun v : B i ≃ᵢ B i => v (x i))
    (Hadamard.trivial (h i) a b hu'))

end PointReflections

end
end PolarHeat.Riemann
