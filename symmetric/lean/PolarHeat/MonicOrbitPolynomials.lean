/-
Normalize the eigenfunctions with leading orbit coefficient one and nonnegative lower coefficients.
-/
import PolarHeat.RadialLinearity
import PolarHeat.LowerOrbitExpansion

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

open scoped NNReal
variable [Fintype (group R)]

def monic (R : ι → Factor V) [Finite (group R)] (v : V) (A : Functional V) : V → ℂ :=
  ((orbitSet R v).card:ℝ) • series A

theorem Polynomial.monic_eigen (h : Polynomial R L q v A) (p : CentralForm R L) :
    ComplexEigen R L (rate (energy R v)) (monic R v A) :=
  (h.spectrum p).scale _

omit [FiniteDimensional ℝ V] in
theorem Polynomial.monic_positive (h : Polynomial R L q v A) :
    0 < (monic R v A 0).re ∧ (monic R v A 0).im = 0 := by
  simp only [monic,Pi.smul_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul,h.pole.2,mul_zero]
  exact ⟨mul_pos (orbit_pos _) h.pole.1,trivial⟩

omit [FiniteDimensional ℝ V] in
theorem Polynomial.expansion (h : Polynomial R L q v A) (p : CentralForm R L)
    (b : Dynkin.Oriented R q) :
    ∃ s : Finset V, (s : Set V) ⊆ LowerDominant R L q v ∧
      ∃ c : s → ℝ≥0, monic R v A = orbitSum R v + ∑ i : s, c i • orbitSum R i.val := by
  obtain ⟨B,hb,rfl⟩ := h.triangular
  have he : monic R v (average R v+B) - orbitSum R v ∈
      Submodule.span ℝ≥0 (orbitSum R '' LowerDominant R L q v) := by
    rw [monic,series_add,smul_add,orbit_series,add_sub_cancel_left]
    exact Submodule.smul_mem _ (⟨_,(orbit_pos (R := R) v).le⟩ : ℝ≥0)
      (hb.lower_expansion p b)
  obtain ⟨s,hs,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ≥0).mp he
  exact ⟨s,hs,c,by rw [hc];abel⟩

end
end PolarHeat.Harmonic
