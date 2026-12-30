/-
After translating the base point, the drift difference is twice the logarithmic gradient.
-/
import PolarHeat.IncidentProduct
import PolarHeat.SheetJets

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem Gauge.slope_near (a : Gauge R q) :
    ∀ᶠ x in 𝓝 (0:V), Free R q x → ∀ v, fderiv ℝ a.h x v =
      a.h x * (Face.jac R (q+x) v - incidentSlope R q x v / 2) := by
  filter_upwards [a.germ.eventuallyEq_nhds,off_near R q] with x he hx h v
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using! (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  have hd := (logWall_deriv h (hx h) v).exp
  rw [zero_smul,add_zero,← show a.h x = exp (logWall R q x) from he.eq_of_nhds] at hd
  exact (fixed_line (a.reg.differentiable (by simp) x) v).unique
    (hd.congr_of_eventuallyEq (ht.eventually he))

lemma radial_translate (hf : ContDiff ℝ 2 f) (R : ι → Factor V) (q x : V) :
    radialOp R f (q+x) =
      rationalOp R q (fun y => f (q+y)) x +
      2 * (Face.jac R (q+x) (gradV (fun y => f (q+y)) x) -
        incidentSlope R q x (gradV (fun y => f (q+y)) x) / 2) := by
  have he : (fun y => f (q+y)) = (fun y => f (y - -q)) := by
    funext y
    rw [sub_neg_eq_add,add_comm]
  have hi (a : V) : ⟪a,gradV (fun y => f (q+y)) x⟫ = fderiv ℝ f (q+x) a := by
    rw [real_inner_comm,gradV_inner,he,translate_deriv hf,sub_neg_eq_add,add_comm x]
  unfold radialOp rationalOp euclidean Face.jac incidentSlope
  simp only [hi]
  rw [he]
  simp only [translate_second hf,translate_deriv hf]
  rw [sub_neg_eq_add,add_comm x q]
  have hs : (∑ i, (R i).m * π * cot ((R i).phase (q+x)) * fderiv ℝ f (q+x) (R i).a) =
      2 * ∑ i, (R i).m / 2 * (π * cot (π * ⟪(R i).a,q+x⟫)) * fderiv ℝ f (q+x) (R i).a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold Factor.phase
    ring
  rw [hs]
  ring
end
end PolarHeat.Stratum
