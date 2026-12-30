/-
The spherical rotation solves the same linear flow as the transvection.
-/
import PolarHeat.MeridianDirection

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

namespace Meridian
variable {a : T} {z : ℝ → ℝ} {y : ℝ → T} (c : Meridian D r a z y)

def develop (z : ℝ → ℝ) (y : ℝ → T) (t : ℝ) := arccos (z t) • dir z y t

variable {M} (g : M.Spherical D r)
include c

theorem d_dir (t : ℝ) :
    ∃ w, HasDerivAt (dir z y) w t ∧
      sin (arccos (z t)) • w =
      cos (arccos (z t)) • (a - (⟪dir z y t,a⟫ / r^2) • dir z y t) := by
  have h := c.d_angle t
  have hd := (h.sin.inv (c.angle t).ne').smul (c.tangent t)
  refine ⟨_,hd,?_⟩
  have he := h.sin.smul hd
  have hi : (fun x => sin (arccos (z x))) • ((fun x => sin (arccos (z x)))⁻¹ • y) = y :=
    funext c.sine
  rw [hi] at he
  have ht := he.unique (c.tangent t)
  rw [cos_arccos (c.interior t).1.le (c.interior t).2.le] at ht ⊢
  rw [smul_sub,smul_smul (z t) (⟪dir z y t,a⟫ / r^2)]
  exact eq_sub_of_add_eq ht

include g in
theorem developed (t : ℝ) :
    M.point (develop z y t) = M.travel (t • a) (M.point (develop z y 0)) := by
  refine M.path_unique (c := fun u => M.point (develop z y u)) (fun s => ?_) t
  obtain ⟨w,hw,he⟩ := c.d_dir s
  obtain ⟨hm,hn⟩ := c.direction g.pos s
  have hd := (c.d_angle s).smul hw
  have ht := (M.smooth_point.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
  change HasDerivAt (fun u => M.point (develop z y u))
    (fderiv ℝ M.point (arccos (z s) • dir z y s)
      (arccos (z s) • w + (⟪dir z y s,a⟫ / r^2) • dir z y s)) s at ht
  rw [add_comm,g.d_move hm hn c.axis (div_mul_cancel₀ _ (pow_ne_zero 2 g.pos.ne')).symm
    (c.angle s).ne' he] at ht
  exact ht

end Meridian

end SymmetricPair
end
end PolarHeat
