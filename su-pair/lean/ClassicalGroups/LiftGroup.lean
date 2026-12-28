/-
A continuous power-sum map supplies the spatial lift and its joint
time derivative on the matrix group.
-/
import ClassicalGroups.RegularAngles

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ}

scoped instance rank_ne : NeZero M.r := ⟨M.rank_pos.ne'⟩

def data (P : M.El) : Coord M.r := fun i => M.summary M.r P i - M.G.extra / 2

def derivative (t : ℝ) (P : M.El) := speed M.G t (M.data P)

theorem data_cont : Continuous M.data := by
  refine continuous_pi fun i => ?_
  exact ((moment_reg (T := M.T) (i.val+1)).cont.sub continuous_const)

theorem data_eq (P Q : M.El) : M.data (P⁻¹ * Q) = sums M.r (coords (M.angles P Q)) := by
  funext i
  simp only [data,summary,M.moment_angles,liftS,add_sub_cancel_right,sums]

theorem data_rotate (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    M.data (b.rotate θ) = sums M.r (coords θ) := by
  funext i
  simp only [data,M.summary_rotate,stats,mAngle,liftS,add_sub_cancel_right,sums]

theorem heat_lift (ht : 0 < t) (P Q : M.El) :
    M.heat t P Q = lifted M.G t (M.data (P⁻¹ * Q)) := by
  rw [M.data_eq,lifted_eq _ ht]
  rfl

theorem heat_shift (ht : 0 < t) (P Q : M.El) :
    M.heat t P Q = M.heat t 1 (P⁻¹ * Q) := by rw [M.heat_lift ht,M.heat_lift ht,inv_one,one_mul]

theorem heat_pos (ht : 0 < t) (P Q : M.El) : 0 < M.heat t P Q :=
  M.G.radial_pos ht (coords_mem _).1

theorem heat_axis (ht : 0 < t) (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    M.heat t 1 (b.rotate θ) = M.G.angular t θ :=
  M.profile_turn (radial_profile _ ht) b θ

theorem heat_time (ht : 0 < t) (P Q : M.El) :
    HasDerivAt (fun s => M.heat s P Q) (M.derivative t (P⁻¹ * Q)) t := by
  apply (lifted_time M.G ht (M.data (P⁻¹ * Q))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact M.heat_lift hs _ _

theorem heat_joint (ht : 0 < t) (P Q : M.El) :
    ContinuousAt (fun p : ℝ × M.El => M.heat p.1 P p.2) (t,Q) := by
  apply ((lifted_joint M.G ht (M.data (P⁻¹ * Q))).comp (x := (t,Q))
    (f := fun p : ℝ × M.El => (p.1,M.data (P⁻¹ * p.2))) (by
      have := M.data_cont
      fun_prop)).congr
  filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with p hp
  exact (M.heat_lift hp _ _).symm

theorem derivative_joint (ht : 0 < t) (P Q : M.El) :
    ContinuousAt (fun p : ℝ × M.El => M.derivative p.1 (P⁻¹ * p.2)) (t,Q) :=
  (speed_joint M.G ht (M.data (P⁻¹ * Q))).comp (x := (t,Q))
    (f := fun p : ℝ × M.El => (p.1,M.data (P⁻¹ * p.2))) (by
      have := M.data_cont
      fun_prop)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
