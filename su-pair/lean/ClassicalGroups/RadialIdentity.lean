/-
The radial part of the matrix Laplacian in power-sum coordinates.
The equality is polynomial in the gaps and holds also on singular tori.
-/
import ClassicalGroups.GroupChain

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E}
    (h : Axes M.T X) {m : ℕ} {F : Coord m → ℝ}

def summary (m : ℕ) (P : M.El) : Coord m := fun i => Polar.moment P (i.val+1)

def stats (m : ℕ) (θ : Coord M.r) : Coord m := fun i => mAngle M.G i.val θ

theorem summary_rotate (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    M.summary m (b.rotate θ) = M.stats m θ :=
  funext fun i => moment_rotate b θ (i.val+1)

include h

theorem drift_equality (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) (k : ℕ) :
    lap M.G.jacobian (mAngle M.G k) θ = M.G.jacobian θ *
      h.laplacian (fun Q => Polar.moment Q (k+1)) (b.rotate θ) := by
  have he : Polar.moment (b.rotate θ) = liftS M.G (coords θ) := funext (moment_rotate _ _)
  rw [radial_moment,h.moment_lap,he,M.kind,M.dim]
  push_cast
  rw [show Complex.re (if M.G = .compactSp then -1 else 1) =
    (if M.G = .compactSp then (-1:ℝ) else 1) by split <;> simp,drift_family]

theorem gamma_equality (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) (k l : ℕ) :
    dot (mAngle M.G k) (mAngle M.G l) θ =
      h.gamma (fun Q => Polar.moment Q (k+1)) (fun Q => Polar.moment Q (l+1)) (b.rotate θ) := by
  rw [dot_moment,h.gamma_moment,moment_rotate,moment_rotate]
  rfl

theorem radial_identity (hf : ContDiff ℝ 2 F) (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    lap M.G.jacobian (F ∘ M.stats m) θ =
    M.G.jacobian θ * h.laplacian (F ∘ M.summary m) (b.rotate θ) := by
  unfold Function.comp summary stats
  rw [angular_chain (u := fun i : Fin m => mAngle M.G i.val) hf M.G.jacobian_smooth
      (fun i => smooth_mAngle _ _),
    h.chain (u := fun i : Fin m => fun Q => Polar.moment Q (i.val+1)) hf
      (fun i => moment_reg _),← second_scale]
  simp only [M.drift_equality h b θ,M.gamma_equality h b θ,moment_rotate,mAngle,liftS]
end Model

end Polar
end
end HeatKernel.ClassicalGroups
