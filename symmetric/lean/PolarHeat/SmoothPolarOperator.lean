/-
All cotangent terms extend smoothly, even at intersections of walls.
-/
import PolarHeat.SimpleSineWall
import PolarHeat.SmoothWallDivision

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Stratum
variable {f g : V → ℝ}

variable [Fintype ι] [FiniteDimensional ℝ V]

/-- The radial operator with the cotangent terms filled in through the walls. -/
def regularOp (R : ι → Factor V) (f : V → ℝ) (x : V) :=
  (∑ i, let v := stdOrthonormalBasis ℝ V i; D v (D v f) x) +
    ∑ i, (R i).m * π * cos ((R i).phase x) *
      filled (R i).a (D (R i).a f) (fun y => sin ((R i).phase y)) x

lemma SmoothFlat.op_smooth (h : SmoothFlat R L f) (p : CentralForm R L) :
    ContDiff ℝ ∞ (regularOp R f) := by
  apply ContDiff.add
  · exact ContDiff.sum (fun i _ => smoothD (smoothD h.smooth _) _)
  apply ContDiff.sum
  intro i _
  have hp : ContDiff ℝ ∞ (R i).phase :=
    contDiff_const.mul (innerSL ℝ (R i).a).contDiff
  exact (contDiff_const.mul hp.cos).mul (filled_smooth (smoothD h.smooth _) hp.sin
    (fun _ => h.wall p i) (fun _ => simple_sine (p.nonzero i))
    (fun _ => sine_projection (p.nonzero i)))

lemma regularOp_eq (hf : ContDiff ℝ ∞ f) (hx : Free R x) :
    regularOp R f x = radialOp R f x := by
  unfold regularOp radialOp
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => DD hf x _ _) (sum_congr rfl ?_)
  intro i _
  rw [filled,if_neg (show sin ((R i).phase x) ≠ 0 from hx i),cot_eq_cos_div_sin,D]
  ring
end
end PolarHeat.Harmonic
