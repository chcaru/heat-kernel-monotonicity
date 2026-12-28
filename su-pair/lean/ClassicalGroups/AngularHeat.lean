/-
The classical divergence-form equation on the full angular space. No
division by J is used, even at a collision or an endpoint.
-/
import ClassicalGroups.Angular

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ}

def bank (t : ℝ) (i : Fin r) := G.wave i.rev t

def nextBank (t : ℝ) (i : Fin r) := G.wave (i.rev.val+1) t

def numerator (t : ℝ) (θ : Coord r) :=
  G.factor r t * blockDet (G.bank t) θ

def velocityDet (t : ℝ) (θ : Coord r) :=
  G.factor r t * bumpDet (G.bank t) (G.nextBank t) θ

theorem numerator_eq (ht : 0 < t) (θ : Coord r) :
    denom θ * G.angular t θ = G.numerator t θ := G.radial_alternant ht (coords θ)

theorem bank_flux (ht : 0 < t) (r : ℕ) :
    FluxEq (G.plain (r := r)) (fun θ => denom θ * G.angular t θ)
      (fun θ => G.plain θ * G.velocityDet t θ) := by
  have h := (flux_block (w := G.weight) (f := G.bank (r := r) t) (g := G.nextBank t)
    (fun i u => FluxAt.mk' (G.wave_deriv i.rev ht) (G.wave_gen i.rev ht u))).smul (G.factor r t)
  convert h using 1 <;> try rfl
  · exact funext (G.numerator_eq ht)
  · funext θ
    exact mul_left_comm ..

theorem factor_time (r : ℕ) (t : ℝ) :
    HasDerivAt (G.factor r) (G.energy (@Fin.val r) * G.factor r t) t := by
  let b := G.energy (@Fin.val r)
  apply ((((hasDerivAt_id' t).const_mul b).exp).div_const (G.ground r)).congr_deriv
  unfold factor b
  ring

theorem numerator_time (ht : 0 < t) (θ : Coord r) :
    HasDerivAt (fun s => G.numerator s θ)
      (G.energy (@Fin.val r) * G.numerator t θ + G.velocityDet t θ) t := by
  have h := time_block (F := fun s => G.bank s) (g := G.nextBank t)
    (fun i u => G.wave_time i.rev ht u) θ
  apply ((G.factor_time r t).fun_mul h).congr_deriv
  rw [mul_assoc]
  rfl

theorem angular_flux (ht : 0 < t) (r : ℕ) :
    FluxEq (G.jacobian (r := r)) (G.angular t)
      (fun θ => G.plain θ * denom θ *
       (G.energy (@Fin.val r) * G.numerator t θ + G.velocityDet t θ)) := by
  have h := (G.denom_flux r).transfer (G.bank_flux ht r)
    (fun θ => (G.angular_analytic ht θ).differentiableAt)
  convert h using 1 <;> try rfl
  funext θ
  rw [← G.numerator_eq ht]
  ring

theorem angular_heat (ht : 0 < t) (θ : Coord r) :
    HasDerivAt (fun s => G.jacobian θ * G.angular s θ)
      (lap G.jacobian (G.angular t) θ) t := by
  rw [(G.angular_flux ht r).laplacian]
  apply ((G.numerator_time ht θ).const_mul (G.plain θ * denom θ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [jacobian,← G.numerator_eq hs]
  ring

theorem angular_regular (ht : 0 < t) {θ : Coord r} (hθ : G.jacobian θ ≠ 0) :
    HasDerivAt (fun s => G.angular s θ)
      (lap G.jacobian (G.angular t) θ / G.jacobian θ) t := by
  simpa only [mul_div_cancel_left₀ _ hθ] using (G.angular_heat ht θ).div_const (G.jacobian θ)
end Family
end
end HeatKernel.ClassicalGroups
