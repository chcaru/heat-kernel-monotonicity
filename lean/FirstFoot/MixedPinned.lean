/-
Differentiating the local slope identity without an upper cofactor.
-/
import FirstFoot.MixedSite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {p : Coeff} {x h : ℝ}

theorem pinned (F : Deformation p)
    (he : ∀ᶠ v in 𝓝 (0 : ℝ), ∃ a, 0 < a ∧ Evaluates x (F.values v) a ∧
      Evaluates x (D (F.values v)) (a*(h-v))) :
    HasDerivAt (F.tau x) (-extract (exp (-x)) (numerator p F.B h)) 0 := by
  obtain ⟨u,hu,hp,hd⟩ := he.self_of_nhds
  rw [F.start] at hp hd
  have hs := F.regular (x := x) (HasSum.summable hp)
  have ht := F.moment (x := x) (HasSum.summable hd)
  have ha : HasDerivAt (fun v => Laurent.slope (F.tilted x v)) (-1) 0 := by
    apply ((hasDerivAt_id' (0:ℝ)).const_sub h).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    obtain ⟨a,ha,hp,hd⟩ := hv
    rw [Laurent.slope,Deformation.tilted,← atRadius_D,totalSum,totalSum,HasSum.tsum_eq hp,
      HasSum.tsum_eq hd,mul_div_cancel_left₀ _ ha.ne']
  have h₀ : totalSum (F.tilted x 0) = u := by
    rw [Deformation.tilted,F.start]
    exact HasSum.tsum_eq hp
  have h₁ : Laurent.slope (F.tilted x 0) = h := by
    rw [Laurent.slope,h₀,Deformation.tilted,F.start,← atRadius_D,totalSum,HasSum.tsum_eq hd,
      sub_zero,mul_div_cancel_left₀ _ hu.ne']
  have hd' : HasDerivAt (fun v => totalSum (D (F.tilted x v)))
      (-1 * totalSum (F.tilted x 0) + Laurent.slope (F.tilted x 0) *
        totalSum (atRadius x (F.gradient 0))) 0 := by
    apply (ha.fun_mul hs.full).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    obtain ⟨a,ha,hp,_⟩ := hv
    rw [Laurent.slope,Deformation.tilted,div_mul_cancel₀ _ (show totalSum _ ≠ 0 by
      rw [totalSum,HasSum.tsum_eq hp]; exact ha.ne')]
  have hc := ht.full.unique hd'
  rw [h₀,h₁] at hc
  have hb : Evaluates x F.B (totalSum (atRadius x (F.gradient 0))) := hs.sum.hasSum
  have hdb : Evaluates x (D F.B) (totalSum (D (atRadius x (F.gradient 0)))) := by
    rw [Evaluates,atRadius_D]
    exact ht.sum.hasSum
  have hz : Evaluates x (numerator p F.B h) 0 := by
    have hz := (hp.plus hdb).minus (hb.scale h)
    rw [show u + totalSum (D (atRadius x (F.gradient 0))) -
      h * totalSum (atRadius x (F.gradient 0)) = 0 by linarith only [hc]] at hz
    exact hz
  apply ((ha.fun_mul hs.lower).fun_sub ht.lower).congr_deriv
  rw [h₁,F.start,extract_zero hz]
  have hL := numerator_low h (HasSum.summable hp) hs.sum ht.sum
  unfold Deformation.B
  unfold low totalSum at hL ⊢
  rw [hL]
  ring

end Mixed

end
end HeatKernel.FirstFoot
