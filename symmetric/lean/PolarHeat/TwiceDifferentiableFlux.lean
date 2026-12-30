/-
C² data suffice for a centered derivative of the weighted flux, including singular walls.
-/
import PolarHeat.GreenIdentity

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open MeasureTheory Module
variable {n : ι → ℕ} {f g : V → ℝ}

lemma limited_one (h : ContDiff ℝ 1 f) : Limited f := by
  refine ⟨h.continuous,fun K hk => ?_⟩
  obtain ⟨b,hb⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    h.locallyLipschitz.locallyLipschitzOn
  exact ⟨b,b.coe_nonneg,fun _ hx _ hy => hb.norm_sub_le hx hy⟩

lemma flux_one (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v : V) :
    ContDiff ℝ 1 (flux f g v) :=
  (hf.of_le (by norm_num)).mul ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

lemma flux_periods (a : Periodic L f) (b : Periodic L g) (hg : ContDiff ℝ 2 g) (v : V) :
    Periodic L (flux f g v) := by
  intro x z hz
  have h (t : ℝ) : g (x-z + t • v) = g (x+t • v) := by rw [sub_add_eq_add_sub,b _ z hz]
  have hd := fixed_line (hg.differentiable (by norm_num) (x-z)) v
  simp_rw [h] at hd
  rw [flux,flux,a x z hz,hd.unique (fixed_line (hg.differentiable (by norm_num) _) v)]

lemma centered_flux (hn : Natural R n) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v : V) :
    Centered (fun y => jac R n y * flux f g v y) x v (jac R n x * term R f g v x) := by
  have h₁ := fixed_line (hf.differentiable (by norm_num) x) v
  have h₂ := fixed_second hg x v v
  have he := Centered.mul (jac_limited R n).1 (flux_one hf hg v).continuous
    (jac_derivative hn x v) (centered_of_deriv (h₁.mul h₂))
  simp only [zero_smul,add_zero] at he
  convert! he using 1
  simp only [term,flux];ring

end
end PolarHeat.Harmonic
