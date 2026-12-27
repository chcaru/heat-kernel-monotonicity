/-
Linear coordinates of the traceless skew-Hermitian tangent space and
the coordinate lines used in the divergence expression.
-/
import MetricHeat.Axes

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

abbrev Params (d : ℕ) := Fin d → ℝ

def direction (i : Fin d) : Params d := Pi.single i 1

def mix (B : Fin d → Mat n) : Params d →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i, v i • B i
    map_add' := by intro x y; simp [add_smul,sum_add_distrib]
    map_smul' := by intro r x; simp [Finset.smul_sum,smul_smul] }

def readOff (B : Fin d → Mat n) : Mat n →L[ℝ] Params d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X i => pairing X (B i)
    map_add' := by
      intro X Y
      ext i
      simp [pairing,add_mul,add_comm]
    map_smul' := by
      intro r X
      ext i
      change pairing (r • X) (B i) = r * pairing X (B i)
      rw [pairing_symm,pairing_smul] }

theorem mix_apply (B : Fin d → Mat n) (x : Params d) :
    mix B x = ∑ i, x i • B i := rfl

theorem mix_direction (B : Fin d → Mat n) (i : Fin d) :
    mix B (direction i) = B i := by
  simp [mix_apply,direction,Pi.single_apply,ite_smul]

theorem Axes.mix_tangent (h : Axes B) (x : Params d) : Tangent (mix B x) := by
  rw [mix_apply]
  exact (directions n).sum_mem (fun i _ => (directions n).smul_mem (x i) (h.tangent i))

theorem Axes.readOff_mix (h : Axes B) (x : Params d) : readOff B (mix B x) = x := by
  funext i
  rw [mix_apply,map_sum,Finset.sum_apply]
  change (∑ j, pairing (x j • B j) (B i)) = _
  have hw (j : Fin d) : pairing (x j • B j) (B i) = (x j) * pairing (B j) (B i) := by
    rw [pairing_symm,pairing_smul]
  simp [hw,h.gram]

theorem Axes.mix_readOff (h : Axes B) {X : Mat n} (hX : Tangent X) :
    mix B (readOff B X) = X := h.reconstruct _ hX

end
end HeatKernel.FirstFoot.MetricHeat
