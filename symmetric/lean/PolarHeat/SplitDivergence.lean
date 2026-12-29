/-
The full divergence-form operator in polar coordinates reduces to the cotangent operator on invariant functions.
-/
import PolarHeat.FluxTrace

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic ContDiff
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {x : V}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] {n : ι → ℕ}

/-- Divergence in an orthonormal coordinate frame. Symmetric difference quotients
also allow the density to be extended by absolute values across other chambers. -/
def coordinateDiv (F : V → V → ℝ) (x : V) :=
  ∑ i, let v := stdOrthonormalBasis ℝ V i
       limUnder (𝓝[>] (0:ℝ)) (centered (fun y => F y v) x v)

/-- Divergence of the metric gradient in orthogonal blocks. The first block is
Euclidean, A is the inverse angular metric and ρ is the coordinate density. -/
def blockLaplacian (ρ : V → W → ℝ) (A : V → W → W →ₗ[ℝ] W)
    (f : V → W → ℝ) (x : V) (z : W) :=
  (coordinateDiv (fun y v => ρ y z * fderiv ℝ (fun u => f u z) y v) x +
   coordinateDiv (fun w v => ρ x w * fderiv ℝ (f x) w (A x w v)) z) / ρ x z

lemma jac_trace {f : V → ℝ} (hn : Natural R n) (hf : ContDiff ℝ ∞ f) (x : V) :
    coordinateDiv (fun y v => jac R n y * fderiv ℝ f y v) x =
      jac R n x * radialOp R f x := by
  have h (v : V) : Centered (fun y => jac R n y * fderiv ℝ f y v) x v
      (jac R n x * (second f x v v + drift R x v * fderiv ℝ f x v)) := by
    simpa [flux,term] using flux_deriv hn (contDiff_const (c := (1:ℝ))) hf x v
  unfold coordinateDiv
  simp only [fun v => (h v).limUnder_eq,← mul_sum,sum_add_distrib]
  rw [drift_sum]
  rfl

lemma radial_trace {f : V → ℝ} (hn : Natural R n) (hf : ContDiff ℝ ∞ f)
    (hx : Free R x) (ρ : V → W → ℝ) (A : V → W → W →ₗ[ℝ] W)
    (hρ : ∀ y, ρ y 0 = jac R n y) :
    blockLaplacian ρ A (fun y _ => f y) x 0 = radialOp R f x := by
  have h0 : coordinateDiv (fun _ _ : W => (0:ℝ)) 0 = 0 := by
    apply sum_eq_zero
    intro i _
    exact Tendsto.limUnder_eq (centered_of_deriv (hasDerivAt_const (0:ℝ) (0:ℝ)))
  simp only [blockLaplacian,hρ,fderiv_const_apply,zero_apply,mul_zero,
    h0,add_zero,jac_trace hn hf]
  exact mul_div_cancel_left₀ _ (jac_pos n hx).ne'
end
end PolarHeat
