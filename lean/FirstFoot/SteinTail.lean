/-
The differentiated Stein tail at a negative zero of the adjacent minor.
-/
import FirstFoot.Deformation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def slope (f : ℤ → ℝ) := totalSum (D f) / totalSum f

def stein (f : ℤ → ℝ) := slope f * low f - low (D f)

theorem stein_formula {f : ℤ → ℝ} (hf : Summable f) (hd : Summable (D f)) :
    HasSum (fun k : ℤ => if k ≤ 0 then (slope f - k) * f k else 0) (stein f) := by
  refine ((((below_sum hf).hasSum.mul_left (slope f)).sub
    (below_sum hd).hasSum)).congr_fun fun k => ?_
  rw [below,below,D]
  split <;> ring

theorem numerator_low {x : ℝ} {P B : ℤ → ℝ} (h : ℝ)
    (hp : Summable (atRadius x P)) (hb : Summable (atRadius x B))
    (hd : Summable (D (atRadius x B))) :
    low (atRadius x (numerator P B h)) =
      low (atRadius x P) + low (D (atRadius x B)) - h*low (atRadius x B) := by
  refine HasSum.tsum_eq ?_
  refine (((below_sum hp).hasSum.add (below_sum hd).hasSum).sub
    ((below_sum hb).hasSum.mul_left h)).congr_fun fun k => ?_
  simp only [below,atRadius,twist,stretch,numerator,D]
  split <;> ring

namespace Deformation

variable {P : ℤ → ℝ} (A : Deformation P)

def tilted (x t : ℝ) := atRadius x (A.values t)

def tau (x t : ℝ) := stein (A.tilted x t)

variable {x u h : ℝ}

theorem pinning (hu : 0 < u) (hp : Evaluates x P u) (hd : Evaluates x (D P) (u*h))
    (hw : Evaluates x (wronskian P A.B) 0) :
    slope (A.tilted x 0) = h ∧
    HasDerivAt (fun t => slope (A.tilted x t)) (-1) 0 ∧
    Evaluates x (numerator P A.B h) 0 := by
  have hs := A.regular (x := x) (HasSum.summable hp)
  have ht := A.moment (x := x) (HasSum.summable hd)
  have h₀ : totalSum (A.tilted x 0) = u := by
    rw [tilted,A.start]
    exact HasSum.tsum_eq hp
  have h₁ : totalSum (D (A.tilted x 0)) = u*h := by
    rw [tilted,A.start,← atRadius_D]
    exact HasSum.tsum_eq hd
  have hb : Evaluates x A.B (totalSum (atRadius x (A.gradient 0))) := hs.sum.hasSum
  have hdb : Evaluates x (D A.B) (totalSum (D (atRadius x (A.gradient 0)))) := by
    rw [Evaluates,atRadius_D]
    exact ht.sum.hasSum
  obtain ⟨hc,he⟩ := Evaluates.numerator_zero hu hp hd hb hdb hw
  refine ⟨by rw [slope,h₁,h₀,mul_div_cancel_left₀ _ hu.ne'],?_,he⟩
  have hn : totalSum (A.tilted x 0) ≠ 0 := by rw [h₀]; exact hu.ne'
  apply (ht.full.div hs.full hn).congr_deriv
  unfold tilted at h₀ h₁
  rw [h₀,h₁]
  field_simp
  linarith only [hc]

theorem derivative (hu : 0 < u) (hp : Evaluates x P u) (hd : Evaluates x (D P) (u*h))
    (hw : Evaluates x (wronskian P A.B) 0) :
    HasDerivAt (A.tau x) (-extract (exp (-x)) (numerator P A.B h)) 0 := by
  obtain ⟨he,ha,hz⟩ := A.pinning hu hp hd hw
  have hs := A.regular (x := x) (HasSum.summable hp)
  have ht := A.moment (x := x) (HasSum.summable hd)
  apply ((ha.fun_mul hs.lower).fun_sub ht.lower).congr_deriv
  rw [he,A.start,extract_zero hz]
  have hL := numerator_low h (HasSum.summable hp) hs.sum ht.sum
  unfold B
  unfold low totalSum at hL ⊢
  rw [hL]
  ring

end Deformation
end Laurent

end
end HeatKernel.FirstFoot
