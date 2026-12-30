/-
The polar differential operator acts on a shifted orbit polynomial by the triangular frequency formula.
-/
import PolarHeat.ShiftedTrace
import PolarHeat.IntegralOrbitSum

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

variable {θ : ℝ}

variable [Fintype ι] (hA : IntegralSum R L A)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma integral_scale (A : Functional V) (c : ℝ) (g : V → ℝ) :
    A (fun v => c * g v) = c * A g :=
  map_smul A c g

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma integral_sum (A : Functional V) (f : ι → V → ℝ) :
    A (fun v => ∑ i, f i v) = ∑ i, A (f i) := by
  rw [show (fun v => ∑ i, f i v) = ∑ i, f i from
    funext fun x => (Finset.sum_apply ..).symm,map_sum]

include hA
omit [Fintype ι] in
theorem IntegralSum.drift (p : CentralForm R L) (i : ι) (hx : ¬(R i).Singular x)
    (θ : ℝ) :
    (R i).m * π * cot ((R i).phase x) * fderiv ℝ (evaluate A θ) x (R i).a =
      -(2*π)^2 * ((R i).m / 2 * A (fun v => string (R i).a v (shifted θ x))) := by
  rw [← hA.row_rule p i hx,hA.slope,← integral_scale,← integral_scale,← integral_scale]
  congr 1
  ext v
  unfold force Factor.phase
  ring

theorem IntegralSum.radial [FiniteDimensional ℝ V] (p : CentralForm R L) (hx : Free R x)
    (θ : ℝ) :
    radialOp R (evaluate A θ) x = -(2*π)^2 * A (fun v => action R v (shifted θ x)) := by
  rw [radialOp,hA.trace]
  have he : (fun v => action R v (shifted θ x)) =
      (fun v => ‖v‖^2 * shifted θ x v) +
      (fun v => ∑ i, (R i).m / 2 * string (R i).a v (shifted θ x)) :=
    funext fun v => action_eq R v _
  rw [he,map_add,integral_sum,mul_add,mul_sum]
  congr 1
  · rw [← integral_scale]
    congr 1
    ext v
    unfold shifted
    ring
  refine sum_congr rfl fun i _ => ?_
  rw [hA.drift p i (hx i),integral_scale]

end
end PolarHeat.Harmonic
