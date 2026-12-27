/-
Laurent expansions around the signed circle w = −exp(c). Only a neighborhood is required.
-/
import FirstFoot.MixedStripIdentity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

def Expansion (c : ℝ) (f : ℝ → ℝ) (a : Coeff) :=
  ∀ᶠ x in 𝓝 c, Evaluates (x-c) a (f x)

namespace Expansion

variable {c : ℝ} {f g : ℝ → ℝ} {a b : Coeff}

theorem summable (h : Expansion c f a) : Summable a := by
  have hs := HasSum.summable h.self_of_nhds
  rw [sub_self,atRadius,show stretch 0 a = a by funext j; simp [stretch]] at hs
  simpa only [twist_twice] using twist_sum hs

theorem congr (h : Expansion c f a) (he : f =ᶠ[𝓝 c] g) : Expansion c g a := by
  filter_upwards [h,he] with x hx heq
  rwa [← heq]

theorem plus (h : Expansion c f a) (k : Expansion c g b) :
    Expansion c (fun x => f x + g x) (a+b) := by
  filter_upwards [h,k] with x hx kx
  exact hx.plus kx

theorem sub (h : Expansion c f a) (k : Expansion c g b) :
    Expansion c (fun x => f x - g x) (a-b) := by
  filter_upwards [h,k] with x hx kx
  exact hx.minus kx

theorem mul (h : Expansion c f a) (k : Expansion c g b) :
    Expansion c (fun x => f x * g x) (conv a b) := by
  filter_upwards [h,k] with x hx kx
  exact hx.mul kx

theorem scale (h : Expansion c f a) (r : ℝ) :
    Expansion c (fun x => r * f x) (r • a) := by
  filter_upwards [h] with x hx
  exact hx.scale r

theorem const (c r : ℝ) : Expansion c (fun _ => r) (r • point.mass) := by
  filter_upwards with x
  refine (hasSum_ite_eq (0:ℤ) r).congr_fun fun k => ?_
  by_cases hk : k = 0 <;> simp [atRadius,stretch,twist,point,hk]

theorem entire (c : ℝ) (ha : Rapid a) : Expansion c (Wronskians.value c a) (twist a) := by
  filter_upwards with x
  rw [Evaluates,atRadius,← twist_stretch,twist_twice,Wronskians.value,series_real,
    Complex.ofReal_re]
  exact (ha _).hasSum

theorem signed_sum (h : Expansion c f a) :
    ∀ᶠ x in 𝓝 c, HasSum (stretch (x-c) (twist a)) (f x) := by
  filter_upwards [h] with x hx
  rwa [← twist_stretch]

theorem vanishing (h : Expansion c f a) (he : ∀ᶠ x in 𝓝 c, f x = 0) : a 0 = 0 := by
  obtain ⟨l,r,hc,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp h.signed_sum
  have hv : ∀ θ, fourier (twist a) θ = 0 := by
    apply vertical (fun u hu => (hb hu).summable) hc
    filter_upwards [h.signed_sum,he] with x hx hx'
    rw [series_real,totalSum,hx.tsum_eq,hx',Complex.ofReal_zero]
  have hi := Contour.average (twist_sum h.summable)
  simp only [hv,Complex.zero_re,twist,Int.natAbs_zero,pow_zero,one_mul] at hi
  simpa [Real.pi_ne_zero] using hi.symm

end Expansion

end Mixed

end
end HeatKernel.FirstFoot
