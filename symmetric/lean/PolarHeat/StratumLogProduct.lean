/-
Split the conjugating density and the polar Jacobian into the regular product and the outer walls.
-/
import PolarHeat.LogarithmicPart
import PolarHeat.StratumLine

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def wallLog (R : ι → Factor V) (q x : V) :=
  ∑ i ∈ walls R q, (R i).m/2 * log ⟪(R i).a,x⟫

lemma off_part (h : ¬inc (q+x) a) :
    logPart q x a + logFactor ⟪a,q+x⟫ =
      log ⟪a,q+x⟫ - if inc q a then log ⟪a,x⟫ else 0 := by
  have hn : π * ⟪a,q+x⟫ ≠ 0 := fun he => h (by rw [inc,he,sin_zero])
  rw [logPart_off h,logFactor,sinc_of_ne_zero hn,log_div h hn,
    log_mul pi_ne_zero (right_ne_zero_of_mul hn)]
  ring

omit [Fintype ι] in
lemma part_sum (e : Line R q d) (i : ι)
    (h : ⟪(R i).a,q⟫ ≠ 0 → ¬inc (q+x) (R i).a ∨
      (|⟪(R i).a,q⟫| = 1 ∧ ⟪(R i).a,x⟫ = 0)) :
    logPart q x (R i).a + logFactor ⟪(R i).a,q+x⟫ =
      (if ⟪(R i).a,q⟫ ≠ 0 then log |⟪(R i).a,q+x⟫| else 0) -
      if |⟪(R i).a,q⟫| = 1 then log ⟪(R i).a,x⟫ else 0 := by
  by_cases hz : ⟪(R i).a,q⟫ = 0
  · rw [logPart,if_pos (inc_zero hz)]
    simp [logFactor,inner_add_right,hz]
  rw [if_pos hz,log_abs]
  rcases h hz with hn|⟨hn,ht⟩
  · rw [off_part hn]
    have he := inc_cases e i
    split_ifs <;> tauto
  rw [logPart,if_pos (inc_wall hn),inner_add_right,ht]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with hh|hh <;>
    simp [hh,logFactor,sinc_of_ne_zero,pi_ne_zero]

theorem log_identity (e : Line R q d)
    (h : ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ¬inc (q+x) (R i).a ∨
      (|⟪(R i).a,q⟫| = 1 ∧ ⟪(R i).a,x⟫ = 0)) :
    logWall R q x + logAmp R (q+x) = logProduct R q (q+x) - wallLog R q x := by
  rw [logWall,logAmp,logProduct,wallLog,walls,sum_filter,sum_filter,← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add,part_sum e i (h i),mul_sub,mul_ite_zero,mul_ite_zero]
end
end PolarHeat.Stratum
