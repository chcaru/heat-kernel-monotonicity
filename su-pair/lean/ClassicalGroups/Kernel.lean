/-
Classical fundamental solutions for the trace sum of squares, without
sign or symmetry assumptions. Pair a forward and a backward solution.
-/
import ClassicalGroups.MovingTest

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open MeasureTheory

variable {T : Anti E} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E}

structure Kernel (h : Axes T X) (P : group T) (K : ℝ → group T → ℝ) : Prop where
  regular : ∀ t, 0 < t → Regular 2 (K t)
  joint : ∀ t, 0 < t → ∀ x, ContinuousAt (Function.uncurry K) (t,x)
  operator : ∀ t, 0 < t → ∀ x, ContinuousAt
    (fun p : ℝ × ↥(group T) => h.laplacian (K p.1) p.2) (t,x)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => K s x) (h.laplacian (K t) x) t
  source : ∀ f, Continuous f →
    Tendsto (fun t => ∫ x, K t x * f x ∂probability T) (𝓝[>] 0) (𝓝 (f P))

namespace Kernel

variable {h : Axes T X} {P Q : group T} {K H : ℝ → group T → ℝ} {t s : ℝ}

def pairing (K H : ℝ → group T → ℝ) (t s : ℝ) :=
  ∫ x, K s x * H (t-s) x ∂probability T

theorem pair_deriv (hk : Kernel h P K) (hh : Kernel h Q H) (hs : s ∈ Set.Ioo 0 t) :
    HasDerivAt (pairing K H t) 0 s := by
  let d := fun r x => h.laplacian (K r) x * H (t-r) x - K r x * h.laplacian (H (t-r)) x
  have hj (r) (hr : r ∈ Set.Ioo 0 t) : 0 < t-r := sub_pos.mpr hr.2
  have he : (∫ x, d s x ∂probability T) = 0 := by
    have hf := hk.regular s hs.1
    have hg := hh.regular (t-s) (hj _ hs)
    unfold d
    rw [integral_sub (integrable_prob ((h.lap_cont hf).fun_mul hg.cont))
      (integrable_prob (hf.cont.fun_mul (h.lap_cont hg))),h.green hf hg,sub_self]
  rw [← he]
  refine haar_time (u := fun r x => K r x * H (t-r) x) (v := d) (Ioo_mem_nhds hs.1 hs.2)
    (fun r hr => (hk.regular _ hr.1).cont.mul (hh.regular _ (hj _ hr)).cont) ?_ ?_
  · intro r hr x
    let A := fun p : ℝ × ↥(group T) => (t-p.1,p.2)
    have ha : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
    have ho := (hh.joint _ (hj _ hr) x).comp (x := (r,x)) ha.continuousAt
    have hp := (hh.operator _ (hj _ hr) x).comp (x := (r,x)) ha.continuousAt
    exact ((hk.operator r hr.1 x).mul ho).sub ((hk.joint r hr.1 x).mul hp)
  intro r hr x
  have hd := (hh.equation _ (hj r hr) x).comp r ((hasDerivAt_id' r).const_sub t)
  apply ((hk.equation _ hr.1 x).mul hd).congr_deriv
  simp [d,sub_eq_add_neg]

theorem pair_const (hk : Kernel h P K) (hh : Kernel h Q H) {r : ℝ}
    (hs : s ∈ Set.Ioo 0 t) (hr : r ∈ Set.Ioo 0 t) : pairing K H t s = pairing K H t r := by
  have hd (x) (hx : x ∈ Set.Ioo 0 t) := pair_deriv hk hh hx
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs hr
end Kernel

end Polar
end
end HeatKernel.ClassicalGroups
