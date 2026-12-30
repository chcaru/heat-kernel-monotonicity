/-
A periodic Weyl-invariant heat profile is fixed by each affine reflection through the face.
-/
import PolarHeat.WholePartition
import PolarHeat.LocalizedCone

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

def AffineHeat (R : ι → Factor V) (G : ℝ → V → ℝ) (q : V) :=
  ∀ t, 0 < t → ∀ i, inc q (R i).a → ∀ x, G t (q + bounce (R i).a x) = G t (q+x)

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma affine_of (c : CentralForm R L) (q : V) (hp : ∀ t, 0 < t → Periodic L (G t))
    (hi : ∀ t, 0 < t → ∀ i x, G t (bounce (R i).a x) = G t x) :
    AffineHeat R G q := by
  intro t ht i he x
  have hh := hp t ht (q + bounce (R i).a x) _ (bounce_period c he)
  rw [show q + bounce (R i).a x - (q - bounce (R i).a q) =
    bounce (R i).a (q+x) by rw [map_add];abel,hi t ht] at hh
  exact hh.symm

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma fixed_iff {f : V → ℝ} :
    (∀ T : stabilizer R q, ∀ x, f (T.val x) = f x) ↔
      ∀ i, inc q (R i).a → ∀ x, f (bounce (R i).a x) = f x := by
  refine ⟨fun h i hi => h (generator (restricted R q) ⟨i,hi⟩),fun h T => ?_⟩
  refine group.generate (P := fun A => ∀ x, f (A x) = f x) (fun _ => rfl) ?_ T.property
  intro i A _ ha x
  exact (h i.val i.property (A x)).trans (ha x)

end
end PolarHeat.Stratum
