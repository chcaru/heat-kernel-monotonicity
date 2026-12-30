/-
Every twice continuously differentiable periodic invariant eigenfunction is smooth across all walls.
-/
import PolarHeat.SpectralMultiplicity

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

variable [Fintype (group R)]

omit [FiniteDimensional ℝ V] in
lemma Polynomial.monic_smooth (h : Polynomial R L q u A) :
    ContDiff ℝ ∞ (monic R u A) := by
  have he : series A = fun x => (evaluate A 0 x : ℂ) + evaluate A (π/2) x * Complex.I :=
    funext fun x => (Complex.re_add_im (series A x)).symm
  rw [monic,he]
  exact contDiff_const.smul (((Complex.ofRealCLM.contDiff).comp (h.integral.eval_smooth 0)).add
    (((Complex.ofRealCLM.contDiff).comp (h.integral.eval_smooth (π/2))).mul contDiff_const))

variable [DiscreteTopology L] [IsZLattice ℝ L] {n : ι → ℕ}

omit [Fintype (group R)] in
theorem ComplexEigen.smooth (hf : ComplexEigen R L t F) (p : CentralForm R L)
    (w : Weyl R) (hn : Natural R n) : ContDiff ℝ ∞ F := by
  letI := group.finite p
  letI : Fintype (group R) := Fintype.ofFinite _
  obtain ⟨q,f⟩ := (Dynkin.arrangement p w).orient
  obtain ⟨P⟩ := make_family p f
  have h := eigenspace_mem.mpr hf
  rw [← (P.complete p f hn t).2.1] at h
  clear hf
  induction h using Submodule.span_induction with
  | mem X h =>
    obtain ⟨i,rfl⟩ := h
    exact (P.spec _ i.property.1).monic_smooth
  | zero => exact contDiff_const
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul _ _ _ ha => exact contDiff_const.smul ha

end
end PolarHeat.Harmonic
