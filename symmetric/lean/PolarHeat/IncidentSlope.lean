/-
Directional logarithmic derivative of the gauge on the regular set.
-/
import PolarHeat.LogarithmicPart
import PolarHeat.HalfDensity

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

def incidentSlope (R : ι → Factor V) (q x v : V) :=
  ∑ i ∈ incident R q, (R i).m * ⟪(R i).a,v⟫ / ⟪(R i).a,x⟫

lemma logPart_deriv (hx : ¬inc (q+x) a) (h : inc q a → ⟪a,x⟫ ≠ 0) (v : V) :
    HasDerivAt (fun t : ℝ => logPart q (x + t • v) a)
      (π * cot (π * ⟪a,q+x⟫) * ⟪a,v⟫ -
        if inc q a then ⟪a,v⟫ / ⟪a,x⟫ else 0) 0 := by
  have he : HasDerivAt (fun t : ℝ => ⟪a,x + t • v⟫) ⟪a,v⟫ 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪a,v⟫).const_add ⟪a,x⟫
  have hs : HasDerivAt (fun t : ℝ => sin (π * ⟪a,q+(x + t • v)⟫))
      (cos (π * ⟪a,q+x⟫) * (π * ⟪a,v⟫)) 0 := by
    simpa only [zero_smul,add_zero,inner_add_right] using!
      ((he.const_add ⟪a,q⟫).const_mul Real.pi).sin
  have hn : ¬inc (q+(x + (0:ℝ) • v)) a := by simpa
  have hg : HasDerivAt (fun t : ℝ => log (sin (π * ⟪a,q+(x+t • v)⟫)) - log Real.pi)
      (π * cot (π * ⟪a,q+x⟫) * ⟪a,v⟫) 0 := by
    convert! (hs.log hn).sub_const (log Real.pi) using 1
    rw [zero_smul,add_zero,cot_eq_cos_div_sin]
    ring
  have hd : HasDerivAt (fun t : ℝ => if inc q a then log ⟪a,x+t • v⟫ else 0)
      (if inc q a then ⟪a,v⟫ / ⟪a,x⟫ else 0) 0 := by
    split
    next hi => simpa [hi] using! he.log (by simpa using h hi)
    next hi => simpa [hi] using! hasDerivAt_const (0:ℝ) (0:ℝ)
  apply (hg.sub hd).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually_ne hn] with u hu
  exact logPart_off hu

theorem logWall_deriv (hx : Free R q x) (hn : ∀ i, ¬inc (q+x) (R i).a) (v : V) :
    HasDerivAt (fun t : ℝ => logWall R q (x + t • v))
      (Face.jac R (q+x) v - incidentSlope R q x v / 2) 0 := by
  unfold logWall Face.jac incidentSlope incident
  rw [sum_filter,sum_div,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert! (logPart_deriv (hn i) (fun hi => hx i (mem_inc.mpr hi)) v).const_mul
    ((R i).m / 2) using 1
  split <;> ring
end
end PolarHeat.Stratum
