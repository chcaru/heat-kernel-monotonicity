/-
The doubled orbit has common derivative minus two pi times the square root of three.
-/
import PolarHeat.RankFourBands

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

lemma double_partial (h : Chart r f) (i) :
    HasDerivAt (fun t : ℝ => axesSum r f 2 (center f+t • f i))
      (if i = 0 then 0 else -(2*π*√3)) 0 := by
  let y := entry r f (center f) i
  have ht : HasDerivAt (fun u : ℝ => cos (2*π*(2*u)))
      (-(4*π*sin (4*π*y))) y := by
    convert! (((hasDerivAt_id' y).const_mul 2).const_mul (2*π)).cos using 1
    ring_nf
  have hu := partial_sum h i ht
  change HasDerivAt (fun t : ℝ => axesSum r f 2 (center f + t • f i))
    (-(4*π*sin (4*π*y))) 0 at hu
  unfold y at hu
  rw [value h] at hu
  split_ifs at hu ⊢
  · rwa [show 4*π*(1/2-gap 3+gap 3) = 2*π by ring,sin_two_pi,mul_zero,neg_zero] at hu
  rw [zero_add,show 4*π*gap 3 = π-π/3 by norm_num [gap];ring,
    sin_pi_sub,sin_pi_div_three] at hu
  convert! hu using 1
  ring

end Full

end
end PolarHeat.ClassicalType
