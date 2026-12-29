/-
The equation on one eigenspace holds against arbitrary even functions on frequency space.
-/
import PolarHeat.Dispersion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


lemma action_sum (R : ι → Factor V) (g : V → ℝ) :
    A.weight (fun v => action R v g) =
      A.weight (fun v => ‖v‖^2 * g v) +
        ∑ i,(R i).m / 2 * A.weight (fun v => string (R i).a v g) := by
  simp_rw [action_eq]
  rw [A.augment,A.distribute (fun i v => (R i).m / 2 * string (R i).a v g)]
  exact congrArg _ (sum_congr rfl fun i _ => A.scale _ _)

variable [FiniteDimensional ℝ V]

lemma radial (q : CentralForm R L) (hp : Periodic L A.poly) (hs : A.Symmetric R)
    (hx : Free R x) :
    radialOp R A.poly x = -(2*π)^2 * A.weight (fun v => action R v (atPoint x)) := by
  rw [radialOp,A.trace,A.action_sum,mul_add,mul_sum]
  congr 1
  · rw [← A.scale]
    exact A.weight_congr fun _ _ => by unfold atPoint;ring
  exact sum_congr rfl fun i _ => A.root q hp hs i (hx i)

structure Eigen (L : Submodule ℤ V) (R : ι → Factor V) (e : ℝ) (A : Packet V) : Prop where
  periodic : Periodic L A.poly
  symmetric : A.Symmetric R
  equation : ∀ x, Free R x → radialOp R A.poly x = -rate e * A.poly x

variable {A} {e : ℝ}

lemma Eigen.extend (q : CentralForm R L) (h : Eigen L R e A) :
    (fun x => A.weight (fun v => action R v (atPoint x))) = e • A.poly := by
  have hc : Continuous (fun x => A.weight (fun v => action R v (atPoint x))) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (action_continuous _ _)
  have he : {x | Free R x}.EqOn
      (fun x => A.weight (fun v => action R v (atPoint x))) (e • A.poly) := by
    intro x hx
    apply mul_left_cancel₀ (show -(2*π)^2 ≠ 0 from neg_ne_zero.mpr (by positivity))
    rw [← A.radial q h.periodic h.symmetric hx,h.equation x hx]
    simp only [Pi.smul_apply,smul_eq_mul,rate];ring
  exact funext fun x => he.closure hc (continuous_const.smul A.smooth.continuous)
    (free_dense q x)

theorem Eigen.test (q : CentralForm R L) (h : Eigen L R e A)
    {g : V → ℝ} (hg : Function.Even g) :
    A.weight (fun v => action R v g) = e * A.weight g := by
  obtain ⟨T,hT⟩ := probe hg
  have he := congrArg T (h.extend q)
  rw [A.interchange,map_smul,A.read hT] at he
  exact (A.weight_congr fun v _ => (action_linear R v T g hT).symm).trans he

end Packet
end
end PolarHeat.Harmonic
