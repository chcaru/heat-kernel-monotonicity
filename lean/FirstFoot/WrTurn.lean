/-
Recover the turn derivative with arbitrary scalar normalization.
-/
import FirstFoot.WrMinor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m : ℕ} {P : ℤ → ℝ} {t s c : ℝ}

theorem series_real (P : ℤ → ℝ) (c x : ℝ) :
    series c P x = (totalSum (stretch (x-c) P) : ℂ) := by
  rw [series,totalSum,Complex.ofReal_tsum]
  exact tsum_congr fun k => by simp [term,stretch,mul_comm]

theorem turn_derivative (hp : Rapid P) (A : Deformation P) (c x : ℝ) :
    HasDerivAt (fun h => value c (A.values h) x) (value c A.B x) 0 := by
  let r := x-c
  have hs : SmoothSum (fun h => stretch r (A.values h)) (fun h => stretch r (A.gradient h)) := by
    obtain ⟨u,hu,hb⟩ := A.bound r
    refine ⟨by rw [A.start]; exact hp r,A.region,u,A.interior,A.connected,A.here,hu,
      fun k h hh => ⟨(A.smooth k h hh).const_mul _,?_⟩⟩
    simpa only [atRadius,twist,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      using (hb k h hh).1
  simp only [value,series_real,Complex.ofReal_re]
  exact hs.full

/-- The turn-dependent scalar is allowed to absorb factors from confluence.
Here the turn has been displaced by h and the first column differentiated. -/
def Turn (f : Heat (m+2)) (t s c : ℝ) (A : Deformation P) :=
  ∃ (a : ℝ → ℝ) (r : ℝ), a 0 ≠ 0 ∧ HasDerivAt a r 0 ∧
    (∀ x, f.trim.eval t x = a 0*exp ((s+1)*x)*value c P x) ∧
    ∀ x, HasDerivAt (fun h => a h*exp ((s+h+1)*x)*value c (A.values h) x)
      (f.tangent.eval t x) 0

theorem Turn.expand {f : Heat (m+2)} {A : Deformation P} (h : Turn f t s c A)
    (hp : Rapid P) :
    ∃ a r : ℝ, a ≠ 0 ∧ (∀ x, f.trim.eval t x = a*exp ((s+1)*x)*value c P x) ∧
      ∀ x, f.tangent.eval t x =
        exp ((s+1)*x)*((r+a*x)*value c P x + a*value c A.B x) := by
  obtain ⟨a,r,hn,ha,he,hd⟩ := h
  refine ⟨a 0,r,hn,he,fun x => ?_⟩
  have hx := ((((hasDerivAt_id' (0:ℝ)).const_add s).add_const 1).mul_const x).exp
  have hi := (hd x).unique ((ha.fun_mul hx).fun_mul (turn_derivative hp A c x))
  rw [hi,A.start,add_zero,one_mul]
  ring

end Wronskians

end
end HeatKernel.FirstFoot
