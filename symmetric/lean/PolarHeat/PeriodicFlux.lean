/-
The periodic flux and its symmetric derivative. A logarithmic cotangent is always multiplied by the density.
-/
import PolarHeat.CenteredIntegral

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {n : ι → ℕ} {f g : V → ℝ}

def flux (f g : V → ℝ) (v x : V) := f x * fderiv ℝ g x v

def term (R : ι → Factor V) (f g : V → ℝ) (v x : V) :=
  f x * (second g x v v + drift R x v * fderiv ℝ g x v) +
  fderiv ℝ f x v * fderiv ℝ g x v

lemma flux_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : V) :
    ContDiff ℝ ∞ (flux f g v) :=
  hf.mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma flux_periodic (a : Periodic L f) (b : Periodic L g) (hg : ContDiff ℝ ∞ g) (v : V) :
    Periodic L (flux f g v) := by
  intro x z hz
  have h (t : ℝ) : g (x-z + t • v) = g (x+t • v) := by rw [sub_add_eq_add_sub,b _ z hz]
  have hd := fixed_line (hg.differentiable (by simp) (x-z)) v
  simp_rw [h] at hd
  rw [flux,flux,a x z hz,hd.unique (fixed_line (hg.differentiable (by simp) _) v)]

lemma flux_deriv (hn : Natural R n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : V) :
    Centered (fun y => jac R n y * flux f g v y) x v (jac R n x * term R f g v x) := by
  have h₁ := fixed_line (hf.differentiable (by simp) x) v
  have h₂ := fixed_second (show ContDiff ℝ 2 g by simpa using contDiff_infty.mp hg 2) x v v
  have he := Centered.mul (jac_limited R n).1 (flux_smooth hf hg v).continuous
    (jac_derivative hn x v) (centered_of_deriv (h₁.mul h₂))
  simp only [zero_smul,add_zero] at he
  convert! he using 1
  simp only [term,flux];ring
end
end PolarHeat.Harmonic
