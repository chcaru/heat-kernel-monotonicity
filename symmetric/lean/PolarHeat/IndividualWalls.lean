/-
Each individual weighted Hessian contribution is bounded and integrable, even at a corner, without canceling different roots.
-/
import PolarHeat.SingularReaction
import PolarHeat.LogPolarMatrix

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Stratum
variable {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {L : Submodule ℤ V} {r : Factor V}

lemma root_sum [FiniteDimensional ℝ V] (hn : Natural R n) (hx : PDE.Free R x)
    (f : V → ℝ) (v : V) :
    second (log ∘ jac R n) x v (gradV f x) = -⟪v,∑ i, rootTerm (R i) f x⟫ := by
  rw [log_matrix hn hx,real_inner_comm,matrix_flip,matrix_symm,inner_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [rootTerm,real_inner_smul_right,real_inner_comm (gradV f x),
    real_inner_comm (R i).a v,gradV_inner,D]

theorem individual (hn : Natural R n) (p : CentralForm R L)
    (h : SmoothFlat R L f) (hc : IsCompact S) (i : κ) :
    ∃ C > 0, ∀ x ∈ S,
      |D (R i).a f x| ≤ C * separation (R i) x ∧
      (¬(R i).Singular x → ‖rootTerm (R i) f x‖ ≤ C / separation (R i) x) ∧
      jac R n x * ‖rootTerm (R i) f x‖ ≤ C := by
  have hw := fun x => h.wall p i (x := x)
  obtain ⟨C,hC,he⟩ := estimate_both (p.nonzero i) h.smooth hw hc
  obtain ⟨B,hB,hb⟩ := normal_linear (p.nonzero i) h.smooth hw hc
  refine ⟨C+B,by positivity,fun x hx => ⟨(hb _ hx).trans
    (mul_le_mul_of_nonneg_right (by linarith) infDist_nonneg),fun hy => ?_,?_⟩⟩
  · exact ((he _ hx).1 hy).trans
      (div_le_div_of_nonneg_right (by linarith) infDist_nonneg)
  by_cases hi : n i = 0
  · have hm := hn i
    rw [hi,Nat.cast_zero] at hm
    simp only [rootTerm,Factor.weight,← hm,zero_mul,zero_div,zero_smul,norm_zero,mul_zero]
    positivity
  exact (mul_le_mul_of_nonneg_right (jac_le n i (Nat.pos_of_ne_zero hi) _) (norm_nonneg _)).trans
    ((he _ hx).2.trans (le_add_of_nonneg_right hB.le))

end
end PolarHeat.Chamber
