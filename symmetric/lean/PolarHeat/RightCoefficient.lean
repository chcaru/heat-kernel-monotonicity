/-
Identify a one-sided coefficient from the limiting derivative of a singular expansion.
-/
import PolarHeat.UniqueCoefficient
import PolarHeat.SmoothLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Extend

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

lemma right_coefficient {f g : ℝ → ℝ} {c u v : ℝ}
    (h : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hc : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c))
    (hl : Tendsto (fun t => (f t - c) / t) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hd : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 v)) : u = v := by
  let w (t : ℝ) := if 0 < t then f t else c
  have hw (s : ℝ) (hs : 0 < s) : HasDerivAt w (g s) s :=
    (h s hs).congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun t ht => if_pos ht)
  have hc' : ContinuousWithinAt w (Set.Ioi 0) 0 := by
    unfold ContinuousWithinAt
    rw [show w 0 = c by simp [w]]
    exact hc.congr' ((eventually_mem_nhdsWithin).mono fun t ht => (if_pos ht).symm)
  have hv := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
    hc' self_mem_nhdsWithin (hd.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hw t ht).deriv.symm))
  apply tendsto_nhds_unique _ ((hasDerivWithinAt_iff_tendsto_slope'
    (Set.self_notMem_Ioi (a := (0:ℝ)))).mp (hv.mono Set.Ioi_subset_Ici_self))
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [slope_def_field,w,show 0 < t from ht]

variable [FiniteDimensional ℝ V]

lemma radial_agree (R : ι → Factor V) (h : f =ᶠ[𝓝 x] g) :
    radialOp R f x = radialOp R g x := by
  simp only [radialOp,second,h.fderiv_eq,h.fderiv.fderiv_eq]

lemma radial_scalar (R : ι → Factor V) (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    radialOp R (c • f) x = c * radialOp R f x := by
  simp only [radialOp,second_scalar hf,fderiv_const_smul (hf.differentiableAt (by norm_num)),
    _root_.smul_apply,smul_eq_mul,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring
end
end PolarHeat.Riemann
