/-
Termwise differentiation of the normalized coefficients and both truncated sums.
-/
import FirstFoot.LaurentZero

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def totalSum (f : ℤ → ℝ) := ∑' k, f k
def low (f : ℤ → ℝ) := totalSum (below f)

structure SmoothSum (f g : ℝ → ℤ → ℝ) : Prop where
  start : Summable (f 0)
  control : ∃ (s : Set ℝ) (u : ℤ → ℝ), IsOpen s ∧ IsPreconnected s ∧ 0 ∈ s ∧
    Summable u ∧ ∀ k t, t ∈ s → HasDerivAt (fun v => f v k) (g t k) t ∧ ‖g t k‖ ≤ u k

namespace SmoothSum

variable {f g : ℝ → ℤ → ℝ} (h : SmoothSum f g)
include h

theorem sum : Summable (g 0) := by
  obtain ⟨_,_,_,_,h0,hs,hb⟩ := h.control
  exact Summable.of_norm_bounded hs fun i => (hb i _ h0).2

theorem full : HasDerivAt (fun t => totalSum (f t)) (totalSum (g 0)) 0 := by
  obtain ⟨_,_,ho,hc,h0,hs,hb⟩ := h.control
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun i t => f t i) (g' := fun i t => g t i) hs ho hc
    (fun i t ht => (hb i t ht).1) (fun i t ht => (hb i t ht).2) h0 h.start h0

theorem lower : HasDerivAt (fun t => low (f t)) (low (g 0)) 0 := by
  apply full (f := fun t => below (f t)) (g := fun t => below (g t))
  obtain ⟨s,u,ho,hc,h0,hs,hb⟩ := h.control
  refine ⟨below_sum h.start,s,u,ho,hc,h0,hs,fun k t ht => ?_⟩
  by_cases hk : k ≤ 0
  · simpa only [below,if_pos hk] using hb k t ht
  simp only [below,if_neg hk,norm_zero]
  exact ⟨hasDerivAt_const t 0,(norm_nonneg _).trans (hb k t ht).2⟩

end SmoothSum

/-- An analytic input near displacement zero. The parameter is the
increment in D. Only first derivatives are required. -/
structure Deformation (P : ℤ → ℝ) where
  values : ℝ → ℤ → ℝ
  gradient : ℝ → ℤ → ℝ
  start : values 0 = P
  normalized : ∀ᶠ t in 𝓝 (0:ℝ), values t 0 = 1
  region : Set ℝ
  interior : IsOpen region
  connected : IsPreconnected region
  here : 0 ∈ region
  smooth : ∀ k t, t ∈ region → HasDerivAt (fun v => values v k) (gradient t k) t
  bound : ∀ x : ℝ, ∃ u : ℤ → ℝ, Summable u ∧ ∀ k t, t ∈ region →
    ‖atRadius x (gradient t) k‖ ≤ u k ∧ ‖D (atRadius x (gradient t)) k‖ ≤ u k

namespace Deformation

variable {P : ℤ → ℝ} (A : Deformation P)

def B := A.gradient 0

theorem zero : A.B 0 = 0 :=
  (A.smooth 0 0 A.here).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq A.normalized)

theorem summable : Summable A.B ∧ Summable (D A.B) := by
  obtain ⟨_,hu,hb⟩ := A.bound 0
  constructor
  · refine Summable.of_norm_bounded hu (fun k => ?_)
    simpa [B,atRadius,twist,stretch] using (hb k 0 A.here).1
  refine Summable.of_norm_bounded hu (fun k => ?_)
  simpa [B,D,atRadius,twist,stretch] using (hb k 0 A.here).2

theorem scaled_deriv (x : ℝ) (k : ℤ) (t : ℝ) (ht : t ∈ A.region) :
    HasDerivAt (fun v => atRadius x (A.values v) k) (atRadius x (A.gradient t) k) t :=
  ((A.smooth k t ht).const_mul (exp (k*x))).const_mul ((-1:ℝ)^k.natAbs)

theorem regular {x : ℝ} (hp : Summable (atRadius x P)) :
    SmoothSum (fun t => atRadius x (A.values t)) (fun t => atRadius x (A.gradient t)) := by
  obtain ⟨u,hs,hb⟩ := A.bound x
  refine ⟨by rwa [A.start],A.region,u,A.interior,A.connected,A.here,hs,fun k t ht =>
    ⟨A.scaled_deriv x k t ht,(hb k t ht).1⟩⟩

theorem moment {x : ℝ} (hp : Summable (atRadius x (D P))) :
    SmoothSum (fun t => D (atRadius x (A.values t)))
      (fun t => D (atRadius x (A.gradient t))) := by
  obtain ⟨u,hs,hb⟩ := A.bound x
  refine ⟨by rwa [A.start,← atRadius_D],A.region,u,A.interior,A.connected,A.here,hs,
    fun k t ht => ⟨(A.scaled_deriv x k t ht).const_mul (k:ℝ),(hb k t ht).2⟩⟩

end Deformation
end Laurent

end
end HeatKernel.FirstFoot
