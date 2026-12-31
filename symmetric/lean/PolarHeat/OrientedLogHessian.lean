/-
Both derivatives of the actual product exist. The mixed wall term is the Euclidean Hessian.
-/
import PolarHeat.OrientedMixedDerivative

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

namespace Chamber

variable {γ : ι → V}

lemma along {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} (hg : DifferentiableAt ℝ g q) (d : V) :
    HasDerivAt (fun s : ℝ => g (q+s • d)) (fderiv ℝ g q d) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add q
  have he : DifferentiableAt ℝ g (q+(0:ℝ) • d) := by simpa
  simpa [Function.comp_def] using he.hasFDerivAt.comp_hasDerivAt 0 hd

theorem AtFace.hessian (h : AtFace R γ q) (v d : V) :
    let g := fun x => log (F R γ q x)
    (∀ᶠ u : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => g (q+u • v+s • d))
      (fderiv ℝ g (q+u • v) d) 0) ∧
    HasDerivAt (fun u : ℝ => deriv (fun s : ℝ => g (q+u • v+s • d)) 0)
      (fderiv ℝ (fderiv ℝ g) q v d) 0 := by
  intro g
  have hg : ContDiffAt ℝ 2 g q := (h.smooth.2.log h.smooth.1.ne').of_le (by decide)
  have hx := ((translated q v).eventually (hg.eventually (by decide))).mono
    (fun _ hu => along (hu.differentiableAt (by decide)) d)
  refine ⟨hx,?_⟩
  have hh := along ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)) v
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun u : ℝ => fderiv ℝ g (q+u • v) d)
  · simpa using hh.clm_apply (hasDerivAt_const (0:ℝ) d)
  exact hx.mono fun _ hu => hu.deriv

end Chamber
end
end PolarHeat.Stratum
