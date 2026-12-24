/-
Two opposite signs of the same bank supply all the neighboring equations.
-/
import FirstFoot.WrBracket

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m : ℕ} {X : Jets.Path m} {f g : Heat m} {s t : ℝ}

/-- On the ordinary ray the scalar is positive. Its sign on the other
ray will drop out. -/
structure Products (X : Jets.Path m) (s : ℝ) (f g : Heat m) : Prop where
  ordinary : ∀ t (ht : 0 < t), ∃ u : ℝ, 0 < u ∧ ∀ x,
    f.eval t x = u*exp ((s+1)*x)*(canon (X.tail ht) 0 x).re
  opposite : Represents X s π g.wr

theorem Products.rep (h : Products X s f g) : Represents X s 0 f.wr := by
  intro t ht
  obtain ⟨u,hu,he⟩ := h.ordinary t ht
  refine ⟨u,hu.ne',fun x => ?_⟩
  rw [Contour.base]
  exact he _

theorem Products.tilt (h : Products X s f g) (ht : 0 < t) (c : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ x, f.eval t x =
      u*exp ((s+1)*x)*value c ((X.tail ht).law c).mass x := by
  obtain ⟨u,hu,he⟩ := h.ordinary t ht
  refine ⟨u*radial (X.tail ht) 0 c,mul_pos hu (radial_pos _ _ _),fun x => ?_⟩
  have hv := change_center c x 0 (X.tail ht)
  rw [Contour.base] at hv
  rw [he,hv]
  unfold value canon
  ring

theorem upper {s r : ℝ} {U : Jets.Path (m+1)} {W : Jets.Path m} {p q : Heat (m+1)}
    (hm : 0 < m) (h : Products U s p q) (k : Products W r q.trim p.trim) :
    Neighbors U W s r 1 := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_,_,h.opposite,k.rep,q.bilinear⟩

theorem lower {s r : ℝ} {U : Jets.Path (m+1)} {W : Jets.Path m} {p q : Heat (m+1)}
    (hm : 0 < m) (h : Products U s p q) (k : Products W r q.trim p.trim) :
    Neighbors W U r s (-1) := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_,_,k.opposite,h.rep,p.reverse⟩

end Wronskians

end
end HeatKernel.FirstFoot
