/-
Reconstruct all invariant eigenfunctions using the coefficients at dominant frequencies.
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

lemma ComplexEigen.conj (hf : ComplexEigen R L t F) : ComplexEigen R L t (star F) := by
  refine ⟨hf.1,?_⟩
  convert! hf.2.scale (-1) using 1
  ext x
  simp

variable [Fintype (group R)] [DiscreteTopology L] [IsZLattice ℝ L] {n : ι → ℕ}

theorem Family.recover (P : Family R L q) (p : CentralForm R L) (h : Dynkin.Oriented R q)
    (hn : Natural R n) [Fintype (Level R L q t)] (hf : ComplexEigen R L t F) :
    F = ∑ i : Level R L q t, extract i.val F • P.poly i.val := by
  classical
  have hx := eigenspace_mem.mpr hf
  rw [← (P.complete p h hn t).2.1] at hx
  clear hf
  induction hx using Submodule.span_induction with
  | mem X he =>
    obtain ⟨i,rfl⟩ := he
    rw [sum_eq_single i]
    · rw [show extract i.val (P.poly i.val) = 1 from by
        simpa [Family.poly] using (P.spec _ i.property.1).extract_monic p h i.property.1.2 le_rfl,one_smul]
    · intro j _ hji
      have he := rate_injective (i.property.2.trans j.property.2.symm)
      have hz := (P.spec _ i.property.1).extract_monic p h j.property.1.2 he.le
      rw [if_neg (fun e => hji (Subtype.ext e))] at hz
      exact (congrArg (· • P.poly j.val) hz).trans (zero_smul ..)
    simp
  | zero => simp
  | add X Y _ _ ha hb =>
    simp only [map_add,add_smul,sum_add_distrib]
    exact congrArg₂ (·+·) ha hb
  | smul c X _ ha =>
    simp only [map_smul,smul_assoc,← smul_sum]
    exact congrArg (c • ·) ha

end
end PolarHeat.Harmonic
