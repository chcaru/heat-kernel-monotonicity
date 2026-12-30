/-
Two terms of the extended forcing, with the collar and the bulk carrying different time powers.
-/
import PolarHeat.MovingCutoff
import PolarHeat.DampedSmooth


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Real
namespace Family

variable {g : E → E → Form E} {f : E → E → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h : ∀ p, Normalized (g p))

variable {χ : E → ℝ}

def extended (g : E → E → Form E) (χ : E → ℝ) (n : ℕ) (q : ℝ × (E × E)) :=
  if 0 < q.1 then defectTerm (g q.2.1) χ n q.1 q.2.2 else 0

def phase (q : E × E) := heatPhase q.2

omit [FiniteDimensional ℝ E] in
lemma nonnegative (q : E × E) : 0 ≤ phase q := by
  rw [phase,heatPhase_eq]
  positivity

omit [FiniteDimensional ℝ E] in
lemma phase_smooth : ContDiff ℝ ∞ (phase (E := E)) := heatPhase_smooth.comp contDiff_snd

theorem formula (g : E → E → Form E) (χ : E → ℝ) (n : ℕ) (q : ℝ × (E × E)) :
    extended g χ n q =
      Damp.value phase (-halfDim E - 1) q * fringe (g q.2.1) χ n q.1 q.2.2 -
      Damp.value phase (-halfDim E + n) q *
        (χ q.2.2 * delta (g q.2.1) (coeff (g q.2.1) n) q.2.2) := by
  rcases lt_or_ge 0 q.1 with ht|ht
  · rw [extended,if_pos ht,Damp.value,Damp.value,if_pos ht,if_pos ht,
      defectTerm,leader,phase,Real.rpow_sub_one ht.ne',Real.rpow_add ht,Real.rpow_natCast,
      show -1/q.1 * heatPhase q.2.2 = -heatPhase q.2.2 / q.1 by ring]
    ring
  rw [extended,if_neg (not_lt.mpr ht),Damp.zero ht,Damp.zero ht,zero_mul,zero_mul,sub_zero]
end Family
end
end PolarHeat.Geometry
