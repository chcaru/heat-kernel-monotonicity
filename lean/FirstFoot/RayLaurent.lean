/-
From a signed Laurent expansion to all the directional inequalities, including their pointwise limits.
-/
import FirstFoot.RayRank

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open Contour

def cis (v : ℝ) := Complex.exp ((v:ℂ)*Complex.I)

def vector (S : Finset ℤ) (c : ℤ → ℝ) (z : ℂ) :=
  ∑ i ∈ S, (c i : ℂ) * Complex.exp ((i:ℂ)*z)

def rotated (u : ℝ) (w : ℂ) := w.im * cos u - w.re * sin u

theorem rot (r t u : ℝ) : rotated u (r * cis t) = r*sin (t-u) := by
  simp [cis,rotated,Complex.exp_re,Complex.exp_im,sin_sub]
  ring

theorem project (S : Finset ℤ) (c : ℤ → ℝ) (x t u : ℝ) :
    rotated u (vector S c (pt x t)) =
      expSum S (fun j => (j:ℝ)) (fun i => c i * sin (i*t-u)) x := by
  rw [vector,rotated,Complex.im_sum,Complex.re_sum,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.exp_re,Complex.exp_im,sin_sub]
  ring

/-- A finite Laurent expansion, together with its winding along a ray.
No information about the number or directions of crossings is required. -/
structure Expansion (t : ℝ) (a : ℝ → ℝ) (l r : ℤ) (S : Finset ℤ)
    (c : ℤ → ℝ) : Prop where
  lo : l < 0
  hi : 0 < r
  range : ∀ i ∈ S, i ≠ 0 ∧ l ≤ i ∧ i ≤ r
  sign : ∀ i ∈ S, aligned c i
  cont : Continuous a
  left : Tendsto a atBot (𝓝 (angle t l))
  right : Tendsto a atTop (𝓝 (angle t r))
  value : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ vector S c (pt x t) = ρ * cis (a x)

namespace Expansion

variable {t : ℝ} {a : ℝ → ℝ} {l r : ℤ} {S : Finset ℤ} {c : ℤ → ℝ}
  (E : Expansion t a l r S c)
include E

theorem saturated (u : ℝ) (hu : |u| < t) : Saturated a (angle t l) (angle t r) u := by
  have hl := E.lo.ne
  have hr := E.hi.ne'
  have hm := graded (i := l) (j := r) hu hl hr (E.lo.trans E.hi).le
  refine ⟨hm,S,fun i => c i * sin (i*t-u),grade t u,⟨?_,?_,?_⟩,E.cont.sub
    continuous_const,?_⟩
  · exact fun i hi j hj hij => graded hu (E.range i hi).1 (E.range j hj).1 hij
  · intro i hi
    obtain ⟨h0,h1,h2⟩ := E.range i hi
    exact ⟨graded hu hl h0 h1,graded hu h0 hr h2⟩
  · exact fun i hi => projected (E.sign _ hi) (E.range _ hi).1 _ _
  intro i x hx
  obtain ⟨ρ,hρ,he⟩ := E.value x
  rw [← project,he,rot,mul_left_comm]
  exact mul_pos hρ hx.signed

theorem directed (j : ℤ) : Directed (fun x => a x - edge j) t := by
  intro x y u hxy hu hx hy
  exact no_reverse E.left E.right E.saturated j hxy hu
    (by linarith) (by linarith)

end Expansion

def Expandable (t : ℝ) (a : ℝ → ℝ) :=
  ∃ l r S c, Expansion t a l r S c

def Approximated (t : ℝ) (a : ℝ → ℝ) :=
  ∃ p : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Expandable t (p k)) ∧
    ∀ x, Tendsto (fun k => p k x) atTop (𝓝 (a x))

theorem Approximated.directed {t : ℝ} {a : ℝ → ℝ} (h : Approximated t a) (j : ℤ) :
    Directed (fun x => a x - edge j) t := by
  intro x y u hxy hu hx hy
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨k,⟨l,r,S,c,he⟩,hk,hk'⟩ := (hp.and
    ((((hl x).sub_const (edge j)).eventually (eventually_gt_nhds hx)).and
      (((hl y).sub_const (edge j)).eventually (eventually_lt_nhds hy)))).exists
  exact he.directed j hxy hu hk hk'


end RayCount

end
end HeatKernel.FirstFoot
