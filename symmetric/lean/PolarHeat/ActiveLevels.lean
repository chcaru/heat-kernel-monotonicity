/-
Every nonempty spectral level contributes a nonzero layer to the heat kernel from the pole.
-/
import PolarHeat.InvariantLayer
import PolarHeat.SpectralReconstruction
import PolarHeat.PolarRegularity

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open Dynkin Module MeasureTheory
open scoped NNReal

variable [Fintype (group R)] {n : ι → ℕ} {τ : Type} {D : Spectrum V τ}

variable [DiscreteTopology L] [IsZLattice ℝ L]

omit [Fintype (group R)] in
theorem Law.active (h : Law L R D) (f : Oriented R q) (t : ℝ) :
    D.layer t ≠ 0 ↔ (Level R L q t).Nonempty := by
  classical
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  letI := group.finite h.form
  letI : Fintype (group R) := Fintype.ofFinite _
  obtain ⟨P⟩ := make_family h.form f
  obtain ⟨n,hn⟩ := h.dimensions
  constructor
  · intro he
    by_contra ha
    haveI : IsEmpty (Level R L q t) := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp ha)
    letI := (level_finite R L q t).fintype
    have hx := P.recover h.form f hn (h.level t)
    rw [sum_of_isEmpty] at hx
    exact he (funext fun x => Complex.ofReal_injective (congrFun hx x))
  rintro ⟨u,hu,rfl⟩ he
  obtain ⟨μ,_,K,b⟩ := exists_average L
  have hf := eigenspace_mem.mp (P.member h.form hu)
  have hs : ContDiff ℝ ∞ (fun x => (P.poly u x).re) :=
    Complex.reCLM.contDiff.comp (P.spec _ hu).monic_smooth
  have hg : Test L R (energy R u) (fun x => (P.poly u x).re) :=
    ⟨hf.1.periodic,hs,hf.1.equation⟩
  have hi := b.coefficient h.toRadialLaw hn hg h.heat h.pole
  have hx := b.mass_pos h.toRadialLaw hn (h.heat 1 one_pos)
  have hp : 0 < (P.poly u 0).re := (P.spec _ hu).monic_positive.1
  simp only [he,Pi.zero_apply,mul_zero,integral_zero] at hi
  exact (mul_pos hp hx).ne hi

end
end PolarHeat.Harmonic
