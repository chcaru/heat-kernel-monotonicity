/-
The logarithm of the exact amplitude factor for full type A.
-/
import PolarHeat.CyclicTriangleGap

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

lemma triangle_log (hn : 4 ≤ n) :
    (logFactor (1/(n:ℝ)-1) - logFactor (1/(n:ℝ))) +
      ((n:ℝ)-2) * (logFactor ((1+1/(n:ℝ))/2-1) - logFactor ((1+1/(n:ℝ))/2)) =
      log (((n:ℝ)-1)*(((n:ℝ)-1)/((n:ℝ)+1))^(n-2)) := by
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ha : 0 < 1/(n:ℝ) := one_div_pos.mpr (by linarith)
  have hb : 1/(n:ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [log_reflect ha hb,log_reflect (by linarith) (by linarith),
    show (1-1/(n:ℝ))/(1/(n:ℝ)) = (n:ℝ)-1 by field_simp,
    show (1-(1+1/(n:ℝ))/2)/((1+1/(n:ℝ))/2) = (((n:ℝ)+1)/(n-1))⁻¹ by
      rw [inv_div];field_simp;ring,log_inv]
  have he : 0 < ((n:ℝ)-1)/((n:ℝ)+1) := div_pos hp (by linarith)
  rw [log_mul hp.ne' (pow_pos he _).ne',log_pow,Nat.cast_sub (by omega),Nat.cast_two,
    ← log_inv,inv_div]

end
end PolarHeat.TypeA
