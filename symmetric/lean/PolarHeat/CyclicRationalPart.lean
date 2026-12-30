/-
The rational part of the type A derivative is strictly positive in all the tested ranks.
-/
import PolarHeat.CyclicSlopeFormula
import PolarHeat.ExceptionalRationalTotals

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Exceptional (reciprocalFactor)

lemma reciprocal_odd : Function.Odd reciprocalFactor := by
  intro a
  simp [reciprocalFactor]
  split <;> simp

theorem Data.foot_rational (h : Data r m e R L) (hij : i ≠ j) :
    0 < ∑ k ∈ Stratum.varying R (point e i j), (R k).m / 2 *
        ⟪(R k).a,direction e j⟫ / ⟪(R k).a,point e i j⟫ := by
  let u := 1/((n:ℝ)-1)
  have hn : 4 ≤ (n:ℝ) := by exact_mod_cast h.rank
  have hu : 0 < u := one_div_pos.mpr (by linarith)
  have hl : u < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hq : reciprocalFactor u = 1/u := by
    rw [reciprocalFactor,abs_of_pos hu,if_neg (by rintro (ha|ha) <;> linarith)]
  have hp : reciprocalFactor (1-u) = 1/(1-u) := by
    rw [reciprocalFactor,abs_of_pos (by linarith),if_neg (by rintro (ha|ha) <;> linarith)]
  have hr : 0 < ((n:ℝ)-2) * reciprocalFactor u - reciprocalFactor (1-u) := by
    rw [hq,hp]
    have hd := one_div_lt_one_div_of_lt hu (show u < 1-u by linarith)
    nlinarith [one_div_pos.mpr hu]
  have he : 0 < mass R (testAt reciprocalFactor (point e i j) (direction e j)) / 2 := by
    rw [h.test_value hij reciprocal_odd]
    exact half_pos (mul_pos (mul_pos h.mult h.size) hr)
  convert! he using 1
  rw [mass,sum_div,Stratum.varying,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  simp only [testAt,reciprocalFactor]
  split_ifs <;> first | (exfalso; tauto) | ring

end
end PolarHeat.TypeA
