/-
Convert ordinary covering geometry and analysis upstairs to sheet estimates for both exclusion arguments.
-/
import PolarHeat.SheetFormula
import PolarHeat.RotatingWalls
import PolarHeat.CompactTransversal
import PolarHeat.MixedSeparation
import PolarHeat.CoverData

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open MeasureTheory

variable {X A : Type} [MetricSpace X] [MetricSpace A] {L Q : Submodule ℤ V}
    {P : LocalFlats X L} {M : LocalFlats A Q} {T : Transvection P} {B : Transvection M}
    {p : A → X} {ι : Type} [Fintype ι] {W : ι → V}


open PDE Deck
variable {τ : Type} [Fintype τ] {R : τ → Factor V} [CompactSpace X]
    [FiniteDimensional ℝ V] [DiscreteTopology L] {F : ℝ → X → X → ℝ}

def Upstairs (T : Transvection P) (R : τ → Factor V) (Q : Submodule ℤ V) : Prop :=
  ∃ (A : Type) (_ : MetricSpace A) (_ : MeasurableSpace A) (_ : BorelSpace A) (_ : CompactSpace A)
    (μ : Measure A) (_ : IsProbabilityMeasure μ)
    (M : LocalFlats A Q) (B : Transvection M) (p : A → X) (k : ℝ → A → A → ℝ)
    (σ : ℝ → ℝ), PolarCover T B p ∧ Nonempty (LaplaceData μ k) ∧ (∀ i, Rotation B.chart (axis R i) B.pole) ∧
    SheetEstimates M μ k σ B.pole B.chart ∧ SheetExpansion Q R σ (translated k B.pole B.chart)

theorem Upstairs.mixed (q : Q ≤ L) (u : Upstairs T R Q) (hf : Canonical F) :
    MixedCover R L Q (onFlat T F) := by
  obtain ⟨A,m,a,b,c,μ,i,M,B,p,k,σ,pc,⟨dp⟩,rot,est,ex⟩ := u
  obtain ⟨ι,ft,W,tr,z⟩ := M.transversal B q
  haveI : Nonempty ι := z.nonempty
  exact ⟨A,m,a,b,c,μ,i,discrete_subgroup q,M,k,σ,B.pole,B.chart,ι,ft,W,_,est,pc.complete,
    rot,tr,z,Nat.cast_pos.mpr Fintype.card_pos,fun _ ht => pc.formula tr dp hf ht,ex⟩

theorem Upstairs.pure (h : CentralForm R L) (w : Weyl R)
    (u : Upstairs T R (corootSpan R)) (hf : Canonical F) :
    CoverData R L (corootSpan R) (onFlat T F) := by
  obtain ⟨A,m,a,b,c,μ,i,M,B,p,k,σ,pc,⟨dp⟩,rot,est,ex⟩ := u
  obtain ⟨ι,ft,W,tr,z⟩ := M.transversal B h.lower
  haveI : Nonempty ι := z.nonempty
  exact ⟨A,m,a,b,c,μ,i,discrete_subgroup h.lower,M,k,σ,B.pole,B.chart,ι,ft,W,_,
    ⟨root_chart h w B.mem pc.complete rot,est.weight,est.semigroup,est.upper,est.localBounds,
      est.half,est.regular⟩,tr,z,Nat.cast_pos.mpr Fintype.card_pos,
    fun _ ht => pc.formula tr dp hf ht,ex⟩
end
end PolarHeat
