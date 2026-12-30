/-
Each actual directional derivative either vanishes everywhere or has finitely many positive zeros, with strict signs near both ends of the time axis.
-/
import PolarHeat.TorusEarlySlope

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V]
    {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

open FlatLaw
include k

theorem Canonical.long_sign (q v : V) :
    (∀ t,0 < t → FlatLaw.slope K q v t = 0) ∨
    (∀ᶠ t in atTop,FlatLaw.slope K q v t < 0) ∨
    ∀ᶠ t in atTop,0 < FlatLaw.slope K q v t := by
  obtain ⟨n,b,rfl⟩ := basis_of_periods L
  rcases (spectralSeries b q v).sign with h|h|h
  · exact .inl fun t ht => by rw [k.frequency ht,h _ ht]
  · right;left
    filter_upwards [eventually_gt_atTop 0,h] with t ht hh
    rwa [k.frequency ht]
  right;right
  filter_upwards [eventually_gt_atTop 0,h] with t ht hh
  rwa [k.frequency ht]

theorem Canonical.slope_zeros (q v : V) :
    (∀ t,0 < t → FlatLaw.slope K q v t = 0) ∨
    {t | 0 < t ∧ FlatLaw.slope K q v t = 0}.Finite ∧
    ((∀ᶠ t in 𝓝[>] 0,FlatLaw.slope K q v t < 0) ∨ ∀ᶠ t in 𝓝[>] 0,0 < FlatLaw.slope K q v t) ∧
    ((∀ᶠ t in atTop,FlatLaw.slope K q v t < 0) ∨ ∀ᶠ t in atTop,0 < FlatLaw.slope K q v t) := by
  refine or_iff_not_imp_left.mpr fun hn => ⟨?_,(k.short_sign q v).resolve_left hn,
    (k.long_sign q v).resolve_left hn⟩
  by_contra hi
  apply hn
  have hu := torus_zeros L q v hi fun t ht => ⟨ht.1,by
    have he : FlatLaw.slope K q v t = 0 := ht.2
    rw [k.slope ht.1] at he
    exact (mul_eq_zero.mp he).resolve_left (gaussianScale_pos ht.1).ne'⟩
  intro t ht
  rw [k.slope ht,hu _ (by positivity),mul_zero]
end
end PolarHeat
