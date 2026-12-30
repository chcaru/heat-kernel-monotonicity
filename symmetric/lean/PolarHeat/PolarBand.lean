/-
Lift the full invariant differential eigenspace faithfully to the weighted Hilbert space.
-/
import PolarHeat.InvariantCompletion
import PolarHeat.SpectralReconstruction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

variable [FiniteDimensional ℝ V] {X Y Z : Lp ℂ 2 μ}

def subspaceMap (R : ι → Factor V) (n : ι → ℕ) (t : ℝ) :
    eigenspace R L t →ₗ[ℂ] Lp ℂ 2 μ :=
  b.embed R n (eigenspace R L t) (fun _ h => (eigenspace_mem.mp h).cont)

/-- The level t of the differential expression, lifted into the Hilbert space. -/
def band (R : ι → Factor V) (n : ι → ℕ) (t : ℝ) : Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.range (b.subspaceMap R n t)

theorem mem_band : X ∈ b.band R n t ↔
    ∃ F : V → ℂ, ∃ hf : ComplexEigen R L t F, b.lift R n F hf.cont = X := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨_,eigenspace_mem.mp F.property,rfl⟩
  rintro ⟨F,hf,rfl⟩
  exact ⟨⟨F,eigenspace_mem.mpr hf⟩,rfl⟩

theorem band_le (R : ι → Factor V) (n : ι → ℕ) (t : ℝ) :
    b.band R n t ≤ b.hilbert R n := by
  intro X hx
  obtain ⟨F,hf,rfl⟩ := b.mem_band.mp hx
  exact Submodule.le_topologicalClosure _ (show _ ∈ LinearMap.range
    (b.embed R n (continuousInvariant L R) (fun _ h => h.1)) from
    ⟨⟨F,hf.cont,hf.periods,hf.inv⟩,rfl⟩)

theorem subspace_injective (p : CentralForm R L) (n : ι → ℕ) (t : ℝ) :
    Function.Injective (b.subspaceMap R n t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro F h
  have hf := eigenspace_mem.mp F.property
  change b.lift R n F.val hf.cont = 0 at h
  refine Subtype.ext (b.definite (n := n) p hf ?_)
  change pair μ R n F.val (star F.val) = 0
  rw [← b.inner_lift R n hf.cont hf.cont,h,inner_zero_right]

end Average

end
end PolarHeat.Harmonic
