/-
Green's identity on the group follows by differentiating the translated
integral. Both differentiations take place in the Haar probability space.
-/
import ClassicalGroups.Calculus

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open MeasureTheory

variable {T : Anti E} {X : Op E} {f g : group T → ℝ}

theorem haar_time {u v : ℝ → group T → ℝ} {t : ℝ} {S : Set ℝ} (hs : S ∈ 𝓝 t)
    (hu : ∀ s ∈ S, Continuous (u s))
    (hv : ∀ s ∈ S, ∀ x, ContinuousAt (Function.uncurry v) (s,x))
    (h : ∀ s ∈ S, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) :
    HasDerivAt (fun s => ∫ x, u s x ∂probability T) (∫ x, v t x ∂probability T) t := by
  have ht := mem_of_mem_nhds hs
  obtain ⟨U,hus,ho,hu'⟩ := mem_nhds_iff.mp hs
  obtain ⟨K,hc,hk',hsub'⟩ := exists_compact_subset ho hu'
  have hk := mem_interior_iff_mem_nhds.mp hk'
  have hsub := hsub'.trans hus
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_univ (X := ↥(group T)))).exists_bound_of_continuousOn
    (f := Function.uncurry v) (fun p hp => (hv _ (hsub hp.1) p.2).continuousWithinAt)
  have hct : Continuous (v t) := continuous_iff_continuousAt.mpr fun x =>
    (hv t ht x).comp (x := x) (f := fun y => (t,y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := probability T)
    (F := u) (F' := v) (bound := fun _ => B) hk ?_ (integrable_prob (hu t ht))
    hct.aestronglyMeasurable ?_ (integrable_const B) ?_).2
  · exact Filter.eventually_of_mem hs fun s h => (hu s h).aestronglyMeasurable
  · exact ae_of_all _ fun x s h => hB (s,x) ⟨h,Set.mem_univ _⟩
  · exact ae_of_all _ fun x s h' => h s (hsub h') x

theorem mean_zero (h : X ∈ T.lie) (hf : Regular 1 f) :
    ∫ x, along h f x ∂probability T = 0 := by
  have hd := (Regular.step (k := 0) hf h).cont
  have H := haar_time (u := fun s x => f (x * ray h s))
    (v := fun s x => along h f (x * ray h s)) (S := Set.univ) (t := 0) univ_mem
    (fun _ _ => hf.cont.comp (continuous_id.mul continuous_const))
    (fun _ _ _ => (hd.comp (continuous_snd.mul ((ray_continuous h).comp continuous_fst))).continuousAt)
    (fun s _ x => hf.deriv h x s)
  simp only [ray_zero,mul_one,integral_mul_right_eq_self] at H
  exact H.unique (hasDerivAt_const _ _)

theorem parts (h : X ∈ T.lie) (hf : Regular 1 f) (hg : Regular 1 g) :
    (∫ x, along h f x * g x ∂probability T) = -(∫ x, f x * along h g x ∂probability T) := by
  have he := mean_zero h (hf.mul hg)
  have hu (P : group T) : along h (fun x => f x * g x) P = along h f P * g P + f P * along h g P := by
    simpa only [along,ray_zero,mul_one] using ((hf.deriv h P 0).fun_mul (hg.deriv h P 0)).deriv
  simp_rw [hu] at he
  rw [integral_add (integrable_prob ((Regular.step (k := 0) hf h).cont.fun_mul hg.cont))
    (integrable_prob (hf.cont.fun_mul (Regular.step (k := 0) hg h).cont))] at he
  exact eq_neg_of_add_eq_zero_left he

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Op E}

theorem Axes.green (h : Axes T Y) (hf : Regular 2 f) (hg : Regular 2 g) :
    (∫ x, h.laplacian f x * g x ∂probability T) =
    ∫ x, f x * h.laplacian g x ∂probability T := by
  simp only [laplacian,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    have hu := h.tangent i
    rw [parts hu (Regular.step (k := 1) hf hu) (hg.lower (by norm_num)),← neg_inj,
      neg_neg,← parts hu (hf.lower (by norm_num)) (Regular.step (k := 1) hg hu)]
  · exact fun i _ => integrable_prob (hf.cont.fun_mul
      (Regular.step (k := 0) (Regular.step (k := 1) hg (h.tangent i)) (h.tangent i)).cont)
  · exact fun i _ => integrable_prob ((Regular.step (k := 0)
      (Regular.step (k := 1) hf (h.tangent i)) (h.tangent i)).cont.fun_mul hg.cont)

theorem Axes.mean_zero (h : Axes T Y) (hf : Regular 2 f) :
    ∫ x, h.laplacian f x ∂probability T = 0 := by
  rw [show h.laplacian f = fun x => ∑ i, along (h.tangent i) (along (h.tangent i) f) x from rfl,
    integral_finsetSum]
  · exact sum_eq_zero fun i _ => Polar.mean_zero _ (Regular.step (k := 1) hf _)
  · exact fun i _ => integrable_prob (Regular.step (k := 0)
      (Regular.step (k := 1) hf (h.tangent i)) (h.tangent i)).cont
end Polar
end
end HeatKernel.ClassicalGroups
