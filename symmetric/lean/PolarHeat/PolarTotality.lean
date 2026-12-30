/-
Density of the finite sums of polar eigenspaces in invariant L² with weight J.
-/
import PolarHeat.PolarBandDimension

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

lemma finite_combinations [Fintype (group R)] (p : CentralForm R L)
    (P : Family R L q) (hf : F ∈ P.span) (n : ι → ℕ) :
    ∃ hc : Continuous F, b.lift R n F hc ∈ ⨆ t, b.band R n t := by
  induction hf using Submodule.span_induction with
  | mem F h =>
    obtain ⟨u,hu,rfl⟩ := h
    have he := eigenspace_mem.mp (P.member p hu)
    refine ⟨he.cont,le_iSup (b.band R n) (rate (energy R u)) ?_⟩
    exact b.mem_band.mpr ⟨_,he,rfl⟩
  | zero =>
    refine ⟨continuous_const,le_iSup (b.band R n) 0 ?_⟩
    exact b.mem_band.mpr ⟨_,ComplexEigen.zero ..,rfl⟩
  | add F G _ _ a c =>
    obtain ⟨hf,h⟩ := a
    obtain ⟨hg,k⟩ := c
    refine ⟨hf.add hg,?_⟩
    rw [b.lift_add R n hf hg]
    exact Submodule.add_mem _ h k
  | smul c F _ a =>
    obtain ⟨hf,h⟩ := a
    refine ⟨continuous_const.smul hf,?_⟩
    rw [b.lift_smul R n hf c]
    exact Submodule.smul_mem _ c h

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem total (p : CentralForm R L) (w : Weyl R) (n : ι → ℕ) :
    (⨆ t, b.band R n t).topologicalClosure = b.hilbert R n := by
  letI := group.finite p
  letI : Fintype (group R) := Fintype.ofFinite _
  obtain ⟨q,f⟩ := (Dynkin.arrangement p w).orient
  obtain ⟨P⟩ := make_family p f
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (iSup_le (b.band_le R n))
      (Submodule.isClosed_topologicalClosure _)
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨F,rfl⟩
  have hc := F.property.1
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨G,hg,he⟩ := P.uniform p f hc F.property.2.1 F.property.2.2 (half_pos hε)
  obtain ⟨hg',h⟩ := b.finite_combinations p P hg n
  exact ⟨_,h,(b.lift_dist R n hc hg' he).trans_lt (half_lt_self hε)⟩

end Average

end
end PolarHeat.Harmonic
