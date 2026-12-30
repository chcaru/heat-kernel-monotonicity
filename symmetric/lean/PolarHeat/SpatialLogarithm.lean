/-
Exact formulas for spatial derivatives of the logarithm of a positive germ.
-/
import PolarHeat.SpatialJetLimits

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace Spatial

lemma reverse_log (h : ContDiffAt ℝ 2 f x) (hp : 0 < f x) :
    f =ᶠ[𝓝 x] fun z => exp (log (f z)) := by
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with z hz using (exp_log hz).symm

lemma log_gradient (h : ContDiffAt ℝ 2 f x) (hp : 0 < f x) (v : V) :
    fderiv ℝ (log ∘ f) x v = fderiv ℝ f x v / f x := by
  rw [eq_div_iff hp.ne',(reverse_log h hp).fderiv_eq,
    first_exp ((h.log hp.ne').differentiableAt (by decide)),exp_log hp]
  exact mul_comm _ _

lemma log_hessian (h : ContDiffAt ℝ 2 f x) (hp : 0 < f x) (u v : V) :
    second (log ∘ f) x u v =
      second f x u v / f x - fderiv ℝ f x u / f x * (fderiv ℝ f x v / f x) := by
  rw [← log_gradient h hp,← log_gradient h hp,eq_sub_iff_add_eq,
    eq_div_iff hp.ne',mul_comm]
  have he : second f x u v = second (fun z => exp (log (f z))) x u v :=
    congrArg (fun L : Form V => L u v) ((reverse_log h hp).fderiv (𝕜 := ℝ)).fderiv_eq
  rw [he,second_exp (h.log hp.ne'),exp_log hp]
  rfl

end Spatial
end
end PolarHeat.Riemann
