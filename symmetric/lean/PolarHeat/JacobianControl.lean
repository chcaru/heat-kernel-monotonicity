/-
Uniform Lipschitz bounds on the compact sets used to differentiate integrals.
-/
import PolarHeat.PolarDensity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def Limited (f : V → ℝ) := Continuous f ∧
  ∀ K : Set V, IsCompact K → ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ K, ∀ y ∈ K,
    ‖f x - f y‖ ≤ b * ‖x-y‖

variable {f g : V → ℝ}

lemma limited_smooth (h : ContDiff ℝ ∞ f) : Limited f := by
  refine ⟨h.continuous,fun K hk => ?_⟩
  obtain ⟨b,hb⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    (show ContDiff ℝ 1 f by simpa using contDiff_infty.mp h 1).locallyLipschitz.locallyLipschitzOn
  exact ⟨b,b.coe_nonneg,fun _ hx _ hy => hb.norm_sub_le hx hy⟩

omit [InnerProductSpace ℝ V] in
lemma Limited.absolute (h : Limited f) : Limited (fun x => |f x|) := by
  refine ⟨h.1.abs,fun K hk => ?_⟩
  obtain ⟨b,hb,hc⟩ := h.2 _ hk
  refine ⟨b,hb,fun x hx y hy => ?_⟩
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hc x hx y hy)

omit [InnerProductSpace ℝ V] in
lemma Limited.mul (hf : Limited f) (hg : Limited g) : Limited (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1,fun K hk => ?_⟩
  obtain ⟨a,ha,ea⟩ := hf.2 _ hk
  obtain ⟨b,hb,eb⟩ := hg.2 _ hk
  obtain ⟨p,hp⟩ := hk.exists_bound_of_continuousOn hf.1.continuousOn
  obtain ⟨q,hq⟩ := hk.exists_bound_of_continuousOn hg.1.continuousOn
  refine ⟨|p| * b + a * |q|,by positivity,fun x hx y hy => ?_⟩
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y)*g y by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_right_comm a]
  exact add_le_add
    (mul_le_mul ((hp x hx).trans (le_abs_self _)) (eb x hx y hy) (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul (ea x hx y hy) ((hq y hy).trans (le_abs_self _)) (norm_nonneg _) (by positivity))

lemma jac_limited (R : ι → Factor V) (n : ι → ℕ) : Limited (jac R n) := by
  let F := fun x => ∏ i, Real.sin ((R i).phase x) ^ n i
  have he : jac R n = (fun x => |F x|) := by
    ext x; simp [jac,F,Finset.abs_prod]
  rw [he]
  have hi (i : ι) : ContDiff ℝ ∞ (R i).phase := contDiff_const.mul (innerSL ℝ (R i).a).contDiff
  exact (limited_smooth (by unfold F;fun_prop)).absolute
end
end PolarHeat.Harmonic
