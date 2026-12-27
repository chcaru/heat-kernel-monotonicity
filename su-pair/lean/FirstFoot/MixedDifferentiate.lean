/-
Differentiate the Laurent expansion on both sides of its reference circle.
-/
import FirstFoot.MixedExpansion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {c : ℝ} {f : ℝ → ℝ} {a b : Coeff}

theorem Expansion.derivative (h : Expansion c f a) :
    Expansion c (deriv f) (D a) := by
  obtain ⟨l,r,hc,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp h.signed_sum
  have hs : ∀ u ∈ Set.Ioo l r, Summable (stretch (u-c) (twist a)) :=
    fun _ h => (hb h).summable
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  have hd : HasDerivAt f (Wronskians.value c (D (twist a)) x) x := by
    have hz : (x:ℂ) ∈ stripSet l r := hx
    apply (locally_differentiated hs hz).real_of_complex.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [series_real,Complex.ofReal_re]
    exact (hb hu).tsum_eq.symm
  rw [hd.deriv,Evaluates,atRadius,twist_stretch,Wronskians.value,series_real,D_twist,
    Complex.ofReal_re]
  simpa only [totalSum,D_twist] using (inside_D hx.1 hx.2 hs).hasSum

theorem ct_integration {g : ℝ → ℝ} (h : Expansion c f a) (k : Expansion c g b) :
    ct (D a) b = -ct a (D b) := by
  have ha := h.derivative.summable
  have hb := k.derivative.summable
  refine (ct_sum ha k.summable).unique ?_
  refine (ct_sum h.summable hb).neg.congr_fun fun j => ?_
  rw [D,D,Int.cast_neg]
  ring

end Mixed

end
end HeatKernel.FirstFoot
