/-
Derive every clause of the spectral lemma for a probability-normalized radial law.
-/
import PolarHeat.InvariantSpectrum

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

theorem Law.chamber (d : Law L R D) (hn : Natural R n)
    (hz : ∀ x, D.layer 0 x = 1) (f : Oriented R q) : ChamberFormula R L q n D := by
  obtain ⟨P⟩ := make_family d.form f
  refine ⟨⟨P.poly,P.basis d.form f hn,?_⟩,d.active f,?_,fun _ hu => d.first_orbit f hu⟩
  · intro _ _ μ _ K b
    exact b.formula d f hn hz P
  intro _
  exact minimum_weight d.form f

omit [Fintype (group R)] in
theorem Law.spectral (d : Law L R D) (hz : ∀ x, D.layer 0 x = 1)
    {G : ℝ → V → ℝ} (he : ∀ t, 0 < t → D.profile t = G t) :
    InvariantSpectrum R L G := by
  letI := group.finite d.form
  letI : Fintype (group R) := Fintype.ofFinite _
  obtain ⟨n,hn⟩ := d.dimensions
  refine ⟨(arrangement d.form d.weyl).orient,?_,inferInstance,n,τ,D,hn,he,?_,hz,d.level,?_,
    fun _ f => d.chamber hn hz f⟩
  · intro _ _
    obtain ⟨μ,h,hk⟩ := exists_average L
    exact ⟨μ,h,hk⟩
  · intro t ht x
    rw [← he t ht]
    exact grouped_profile D ht x
  intro r ε hε
  filter_upwards [eventually_gt_atTop 0,D.uniform_tail r ε hε] with t ht h
  rwa [← he t ht]

end
end PolarHeat.Harmonic
