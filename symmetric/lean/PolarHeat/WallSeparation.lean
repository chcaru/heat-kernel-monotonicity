/-
The converse sine estimate and domination of the Jacobian by each sine with positive multiplicity.
-/
import PolarHeat.SineWallDistance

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

lemma walls_nonempty (r : Factor V) : {y | r.Singular y}.Nonempty :=
  ⟨0,by simp [Factor.Singular,Factor.phase]⟩

lemma separation_pos (hx : ¬r.Singular x) : 0 < separation r x := by
  have hc : IsClosed {y | r.Singular y} := by
    unfold Factor.Singular Factor.phase
    exact isClosed_eq (by fun_prop) continuous_const
  exact (hc.notMem_iff_infDist_pos (walls_nonempty r)).mp hx

lemma sine_upper (hr : r.a ≠ 0) (x : V) :
    |sin (r.phase x)| ≤ (π*‖r.a‖)*separation r x := by
  have hp := norm_pos_iff.mpr hr
  rw [← div_le_iff₀' (mul_pos pi_pos hp),separation,le_infDist (walls_nonempty r)]
  intro y (hy : sin (r.phase y) = 0)
  rw [div_le_iff₀' (mul_pos pi_pos hp),← sub_zero (sin (r.phase x)),← hy]
  refine (abs_sin_sub_sin_le ..).trans ?_
  rw [Factor.phase,Factor.phase,← mul_sub,← inner_sub_right,abs_mul,abs_of_pos pi_pos,
    mul_assoc,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) pi_pos.le

lemma jac_le (n : κ → ℕ) (i : κ) (hi : 0 < n i) (x : V) :
    jac R n x ≤ |sin ((R i).phase x)| := by
  classical
  rw [jac,← mul_prod_erase _ _ (mem_univ i)]
  refine (mul_le_of_le_one_right (by positivity)
    (prod_le_one (fun _ _ => by positivity) fun j _ =>
      pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).trans ?_
  exact pow_le_of_le_one (abs_nonneg _) (abs_sin_le_one _) hi.ne'

end
end PolarHeat.Chamber
