/-
Identify the complete Hessian of log J, its quadratic sign and all mixed entries.
-/
import PolarHeat.LogPolarDensity
import PolarHeat.MixedMass

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

theorem log_matrix (hn : Natural R n) (hx : Free R x) (u v : V) :
    second (log ∘ jac R n) x u v = -⟪matrix R x u,v⟫ := by
  have hd : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have ht := ((log_smooth hn hx).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hs := (ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_def,map_zero,add_zero] at hs
  apply hs.unique
  have h : HasDerivAt (fun s : ℝ => drift R (x+s • u) v) (-⟪matrix R x u,v⟫) 0 := by
    rw [matrix_symm,← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [neg_mul] using ((R i).cot_deriv x u (hx i)).mul_const ⟪(R i).a,v⟫
  apply h.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (show ∀ᶠ z in 𝓝 (x+(0:ℝ) • u), Free R z by
    simpa using regular_nearby hx)] with t ht'
  exact log_direction hn ht' v

theorem log_mixed (hn : Natural R n) (hx : Free R x) (u v : V) :
    second (log ∘ jac R n) x u v = π ^ 2 * mass R (mixedTest x u v) := by
  rw [log_matrix hn hx,matrix_symm,mass,mul_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by unfold Factor.weight Factor.phase mixedTest cosec; ring

theorem log_concave (hn : Natural R n) (hx : Free R x) (v : V) :
    second (log ∘ jac R n) x v v ≤ 0 := by
  rw [log_matrix hn hx,real_inner_comm]
  exact neg_nonpos.mpr (matrix_pos R x v)

end
end PolarHeat.Harmonic
