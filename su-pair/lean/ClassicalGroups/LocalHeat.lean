/-
A localized maximum principle for the two components of the conjugated gradient.
-/
import ClassicalGroups.MovingBall

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

structure Subsolution (F : Scalar) (t x y : ℝ) : Prop where
  horiz : ContDiff ℝ 2 (fun r => F t r y)
  vert : ContDiff ℝ 2 (F t x)
  heat : ∃ d : ℝ, HasDerivAt (fun r => F r x y) d t ∧ d ≤ diffusion F t x y

theorem second_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun s => f s + g s)) x = deriv (deriv f) x + deriv (deriv g) x := by
  simpa using second_sub hf hg (-1) x

def plus (F G : Scalar) : Scalar := fun t x y => F t x y + G t x y

theorem Subsolution.add (hf : Caloric F) (hg : Subsolution G t x y) (ht : 0 < t) :
    Subsolution (plus F G) t x y := by
  obtain ⟨d,hd,h⟩ := hg.heat
  refine ⟨(hf.horiz t ht y).add hg.horiz,(hf.vert t ht x).add hg.vert,
    _,(hf.heat t ht x y).fun_add hd,?_⟩
  unfold diffusion dx dy plus at *
  rw [second_add (hf.horiz t ht y) hg.horiz,second_add (hf.vert t ht x) hg.vert]
  exact add_le_add le_rfl h |>.trans_eq (by ring)

variable {w z : Scalar} {A : ℝ → ℝ → ℝ}

theorem localized (ht : 0 < t) (hm : Maximum F t x y)
    (ha : Slope A x y a b) (hw : Caloric w) (hz : Subsolution z t x y) (h0 : w t x y = 0)
    (he : ∀ᶠ r in 𝓝 x, ∀ᶠ s in 𝓝 y, ∀ u, F u r s = z u r s - A r s * w u r s) :
    0 ≤ a * dx w t x y + b / 3 * dy w t x y := by
  have hx := subtract_product hm.horiz
    (show (fun r => F t r y) =ᶠ[𝓝 x] fun r => z t r y - A r y * w t r y by
      filter_upwards [he] with r hr using hr.self_of_nhds t)
    (hz.horiz).contDiffAt ha.xreg (hw.horiz t ht y).contDiffAt h0 ha.first
  have hy := subtract_product hm.vert
    (show F t x =ᶠ[𝓝 y] fun s => z t x s - A x s * w t x s by
      filter_upwards [he.self_of_nhds] with s hs using hs t)
    (hz.vert).contDiffAt ha.yreg (hw.vert t ht x).contDiffAt h0 ha.second
  obtain ⟨d,hd,h1⟩ := hz.heat
  have hd : HasDerivAt (fun u => F u x y)
      (d - A x y * diffusion w t x y) t := by
    simp only [he.self_of_nhds.self_of_nhds]
    exact hd.fun_sub ((hw.heat t ht x y).const_mul _)
  have hl := MatrixHeat.time_min hd.neg ht (fun s hs => neg_le_neg (hm.past s hs))
  unfold diffusion at hl h1
  change deriv (deriv (fun r => z t r y)) x - A x y * deriv (deriv (fun r => w t r y)) x ≤ _ at hx
  change dx (dx z) t x y - A x y * dx (dx w) t x y ≤ 2*a*dx w t x y at hx
  change dy (dy z) t x y - A x y * dy (dy w) t x y ≤ 2*b*dy w t x y at hy
  linarith

theorem cross {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv fun s => (f s - f x) * g s) x =
      deriv (deriv f) x * g x + 2*deriv f x*deriv g x := by
  have hf' := ((hf.of_le (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).deriv' (n:=1)).differentiable one_ne_zero
  have hg' := ((hg.of_le (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).deriv' (n:=1)).differentiable one_ne_zero
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have he : deriv (fun s => (f s - f x)*g s) =
      fun s => deriv f s * g s + (f s - f x)*deriv g s :=
    funext fun s => (((df s).hasDerivAt.sub_const _).fun_mul (dg s).hasDerivAt).deriv
  rw [he]
  exact (((hf' x).hasDerivAt.fun_mul (dg x).hasDerivAt).fun_add
    (((df x).hasDerivAt.sub_const _).fun_mul (hg' x).hasDerivAt)).congr_deriv (by ring) |>.deriv

def correction (F G : Scalar) (a : ℝ) : Scalar :=
  fun t x y => (F t x y - a)*G t x y

theorem at_contact (hf : ContDiff ℝ 2 (fun r => F t r y)) (hf' : ContDiff ℝ 2 (F t x))
    (hg : ContDiff ℝ 2 (fun r => G t r y)) (hg' : ContDiff ℝ 2 (G t x))
    (hf0 : HasDerivAt (fun u => F u x y) a t) (hg0 : DifferentiableAt ℝ (fun u => G u x y) t)
    (h : a*G t x y ≤ diffusion F t x y * G t x y + dx F t x y * dx G t x y +
      dy F t x y * dy G t x y / 3) :
    Subsolution (correction F G (F t x y)) t x y := by
  refine ⟨(hf.sub contDiff_const).mul hg,(hf'.sub contDiff_const).mul hg',
    _,(hf0.sub_const _).fun_mul hg0.hasDerivAt,?_⟩
  unfold correction diffusion dx dy at *
  rw [cross hf hg,cross hf' hg']
  simpa only [sub_self,zero_mul,add_zero] using h.trans_eq
    (show _ = (_ + _)/2 + (_ + _)/6 by ring)
end
end HeatKernel.FirstFoot.Triangle
