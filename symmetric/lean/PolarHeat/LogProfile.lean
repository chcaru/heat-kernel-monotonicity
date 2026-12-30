/-
A finite operator limit for the Hessian of the corrected logarithm.
-/
import PolarHeat.PulseProfile

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

lemma log_first {f : D → ℝ} (hf : DifferentiableAt ℝ f x) (hp : 0 < f x) (v : D) :
    fderiv ℝ (fun y => log (f y)) x v = fderiv ℝ f x v / f x := by
  rw [(hf.hasFDerivAt.log hp.ne').fderiv,_root_.smul_apply,smul_eq_mul,div_eq_inv_mul]

lemma log_mixed {f : D → ℝ} (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) (u v : D) :
    second (fun y => log (f y)) x u v =
      (second f x u v * f x - fderiv ℝ f x v * fderiv ℝ f x u) / (f x)^2 := by
  have ha := fixed_twice (hf.log hp.ne') u v
  have hb := (fixed_twice hf u v).div (fixed_line (hf.differentiableAt (by decide)) u)
    (by simpa using hp.ne')
  simp only [zero_smul,add_zero] at hb
  refine ha.unique (hb.congr_of_eventuallyEq ?_)
  have he : Tendsto (fun t : ℝ => x+t • u) (𝓝 0) (𝓝 x) := by
    simpa using! ((show Continuous (fun t : ℝ => x+t • u) by fun_prop).tendsto 0)
  filter_upwards [along_twice hf u,he.eventually (hf.continuousAt.eventually (lt_mem_nhds hp))]
    with s hd hs using log_first hd hs v

namespace PlaneExpansion
variable (a : PlaneExpansion G b) (hb : 2 < b)

def logarithm (t : ℝ) (y : D) := log (a.profile t y)

include hb

lemma log_limit [FiniteDimensional ℝ D] :
    ∃ L, Tendsto (fun p => fderiv ℝ (fderiv ℝ (a.logarithm p.1)) p.2)
      (startFilter D) (𝓝 L) := by
  apply start_op
  intro u
  apply start_op
  intro v
  have h := a.initial hb
  have hh := (((a.hessian hb u v).mul h).sub ((a.gradient hb v).mul
    (a.gradient hb u))).div (h.pow 2) (by norm_num)
  refine ⟨_,hh.congr' ?_⟩
  filter_upwards [start_pos,h.eventually (lt_mem_nhds one_pos)] with p ht hp
  exact (log_mixed (a.regular ht).contDiffAt hp u v).symm

end PlaneExpansion
end
end PolarHeat.Riemann
