/-
Continuity of the derivative at the removable collision. The expansion
of the numerator alone need not control the derivative of the quotient.
We also use the expansion of its derivative to one lower order.
-/
import FirstFoot.RadialWitness

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Radial
noncomputable section

variable {f g : ℝ → ℝ} {x t y a b : ℝ} {d : ℕ}

/-- A derivative in a neighborhood, continuous at the specified point. -/
def RegularAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ u in 𝓝 x, DifferentiableAt ℝ f u) ∧ ContinuousAt (deriv f) x

theorem RegularAt.smooth (h : ContDiff ℝ 1 f) : RegularAt f x :=
  ⟨Eventually.of_forall (h.differentiable one_ne_zero), h.continuous_deriv_one.continuousAt⟩

theorem RegularAt.cont (h : RegularAt f x) : ContinuousAt f x :=
  h.1.self_of_nhds.continuousAt

theorem RegularAt.mul (hf : RegularAt f x) (hg : RegularAt g x) :
    RegularAt (fun u => f u * g u) x := by
  refine ⟨(hf.1.and hg.1).mono (fun _ h => h.1.fun_mul h.2), ?_⟩
  apply ((hf.2.mul hg.cont).add (hf.cont.mul hg.2)).congr_of_eventuallyEq
  filter_upwards [hf.1,hg.1] with u h k
  exact (h.hasDerivAt.fun_mul k.hasDerivAt).deriv

theorem RegularAt.div (hf : RegularAt f x) (hg : RegularAt g x) (hn : g x ≠ 0) :
    RegularAt (fun u => f u / g u) x := by
  have he := hg.cont.eventually_ne hn
  constructor
  · filter_upwards [hf.1,hg.1,he] with u h k hu
    exact (h.hasDerivAt.fun_div k.hasDerivAt hu).differentiableAt
  apply (((hf.2.mul hg.cont).sub (hf.cont.mul hg.2)).div (hg.cont.pow 2)
    (pow_ne_zero 2 hn)).congr_of_eventuallyEq
  filter_upwards [hf.1,hg.1,he] with u h k hu
  exact (h.hasDerivAt.fun_div k.hasDerivAt hu).deriv

theorem RegularAt.comp (hf : RegularAt f (g x)) (hg : RegularAt g x) :
    RegularAt (fun u => f (g u)) x := by
  have he := hg.cont.eventually hf.1
  constructor
  · filter_upwards [he,hg.1] with u h k
    exact h.comp u k
  apply ((hf.2.comp hg.cont).mul hg.2).congr_of_eventuallyEq
  filter_upwards [he,hg.1] with u h k
  exact (h.hasDerivAt.comp u k.hasDerivAt).deriv

theorem RegularAt.pow (hf : RegularAt f x) (k : ℕ) :
    RegularAt (fun u => f u ^ k) x :=
  RegularAt.comp (f := fun z : ℝ => z^k) (RegularAt.smooth (contDiff_id.pow k)) hf

theorem remove_regular (hd : ∀ u, HasDerivAt f (g u) u)
    (hf : Expansion (d+1) f a b) (hg : Expansion d g a b) :
    RegularAt (remove (d+1) f a) 0 := by
  let D := (↑(d+1).factorial : ℝ)
  let n := (↑(d+1:ℕ) : ℝ)
  have en : D = n * d.factorial := by
    unfold D n
    rw [Nat.factorial_succ,Nat.cast_mul]
  have pn : n ≠ 0 := by unfold n; positivity
  have pd : (d.factorial : ℝ) ≠ 0 := by positivity
  have pD : D ≠ 0 := by rw [en]; exact mul_ne_zero pn pd
  have off (u : ℝ) (hu : u ≠ 0) : HasDerivAt (remove (d+1) f a)
      (D * ((g u - a/d.factorial*u^d)/u^(d+1) -
        n*((f u - a/D*u^(d+1))/u^(d+1+1)))) u := by
    have ht := ((hd u).const_mul D).fun_div ((hasDerivAt_id' u).pow (d+1))
      (pow_ne_zero _ hu)
    refine (ht.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_ne_nhds hu] with v hv
      rw [remove, if_neg hv]
      rfl
    simp only [Pi.pow_apply]
    rw [Nat.add_sub_cancel,show (↑(d+1:ℕ):ℝ) = n from rfl,en]
    simp only [pow_succ]
    field_simp
    ring
  constructor
  · apply Eventually.of_forall
    intro u
    by_cases hu : u = 0
    · exact hu.symm ▸ hf.derivative.differentiableAt
    exact (off u hu).differentiableAt
  rw [continuousAt_iff_punctured_nhds,hf.derivative.deriv]
  have limit := (hg.sub (hf.const_mul n)).const_mul D
  have he : D * (b/↑(d+1).factorial - n*(b/↑(d+1+1).factorial)) = b/(↑(d+1:ℕ)+1:ℝ) := by
    rw [Nat.factorial_succ (d+1),Nat.cast_mul,Nat.cast_succ (d+1)]
    change D * (b/D - n*(b/((n+1)*D))) = b/(n+1)
    have hn : 0 < n := by unfold n; positivity
    field_simp
    ring
  rw [he] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (off u hu).deriv.symm

theorem System.regular {F : ℕ → ℕ → ℝ → ℝ} (h : System (d+1) y F) :
    RegularAt (remove (d+1) (F 0 0) (F (d+1) 0 0)) 0 := by
  have hf := h.expand (d+1) 0 0 (by omega)
  have hg := (h.expand d 1 0 (by omega)).add ((h.expand d 0 1 (by omega)).scale y)
  simp only [Nat.zero_add,Nat.one_add,Nat.cast_succ,h.2 d (by omega) 1,h.2 d (by omega) 2,
    mul_zero,add_zero] at hf hg
  refine remove_regular (h.1 0 0) hf ?_
  convert hg using 1
  ring

theorem joined_regular (d : ℕ) (ht : 0 < t) (y : ℝ) :
    RegularAt (joined (d+1) ht y) 0 := by
  have h := (system (d+1) ht y).regular
  rwa [show selected (d+1) ht y (d+1) 0 0 = Edge.coeff (d+1+1) t y 1 from
    congrFun (restored (d+1) ht y) 1] at h

theorem sinc_regular : RegularAt sinc 0 := by
  have hg := order_zero (Real.hasDerivAt_cos 0)
  rw [cos_zero,sin_zero,neg_zero] at hg
  have h := remove_regular Real.hasDerivAt_sin (raise Real.hasDerivAt_sin sin_zero hg) hg
  rwa [sine_remove] at h

end
end HeatKernel.FirstFoot.Radial
