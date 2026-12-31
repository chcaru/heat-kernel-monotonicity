/-
The full orthogonal group preserving the lattice and density and normalizing the Weyl action is finite.
-/
import PolarHeat.ExtraDistance
import PolarHeat.FiniteWeyl

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

def symmetries (R : ι → Factor V) (L : Submodule ℤ V) (n : ι → ℕ) :
    Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {T | Extra R L n T}
  one_mem' := ⟨fun _ => Iff.rfl,fun A => by simp,fun _ => rfl⟩
  inv_mem' h := Extra.inverse h
  mul_mem' := by
    intro T U h k
    refine ⟨fun z => (k.periods _).trans ?_,fun A => ?_,fun z => ?_⟩
    · exact h.periods _
    · simpa [mul_assoc] using (k.normalizes A).trans (h.normalizes _)
    · exact (h.density _).trans (k.density _)

theorem finite_symmetries [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] :
    Finite (symmetries R L n) := by
  obtain ⟨d,b,hb⟩ := basis_of_periods L
  let S (i : Fin d) := Metric.closedBall (0:V) ‖b i‖ ∩ (L : Set V)
  haveI : ∀ i, Finite (S i) := fun _ => (finite_period_ball L 0 _).to_subtype
  have h (i : Fin d) : b i ∈ L := by
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  let f (g : symmetries R L n) (i : Fin d) : S i :=
    ⟨g.val (b i),by simp [Metric.mem_closedBall],(g.property.periods _).mp (h i)⟩
  apply Finite.of_injective f
  intro g k e
  have he : g.val.toLinearEquiv.toLinearMap = k.val.toLinearEquiv.toLinearMap :=
    b.ext fun i => congrArg Subtype.val (congrFun e i)
  exact Subtype.ext (LinearIsometryEquiv.ext fun x => LinearMap.congr_fun he x)
end
end PolarHeat.Enlarged
