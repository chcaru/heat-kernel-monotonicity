/-
Rational certificate for a local Fourier comparison. Conversion uses only ordered real arithmetic and the exponential enclosure.
-/
import ClassicalGroups.FractionBarrier
import ClassicalGroups.RationalExp

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

theorem lit0 : (0:RatPoint).value = 0 := by rw [value_lit];norm_num
theorem lit1 : (1:RatPoint).value = 1 := by rw [value_lit];norm_num
theorem lit2 : (2:RatPoint).value = 2 := by rw [value_lit];norm_num
theorem lit3 : (3:RatPoint).value = 3 := by rw [value_lit];norm_num
theorem lit4 : (4:RatPoint).value = 4 := by rw [value_lit];norm_num
theorem lit10 : (10:RatPoint).value = 10 := by rw [value_lit];norm_num
theorem lit80 : (80:RatPoint).value = 80 := by rw [value_lit];norm_num

structure Site where
  A : RatPoint
  a : RatPoint
  q : RatPoint
  U : RatPoint
  D : RatPoint
  k : RatPoint

namespace Site
variable (S : Site)

def check : Bool :=
  (0:RatPoint).le S.a &&
  (1:RatPoint).le (S.q * low S.a) &&
  S.q.le (frac 6 10) &&
  (4*S.A*(4*S.q^4+10*S.q^9)).le S.D &&
  (2*S.A-1).le S.U &&
  (80*S.A*S.q^9*(2+S.A)).le ((S.U-(2*S.A-1))*(2-S.A)) &&
  (0:RatPoint).le S.U

theorem bounds (h : S.check = true) (ha : S.a.value ≤ rate n t) (hA : rate n t ≤ S.A.value) :
    Bounds n t S.A.value S.q.value S.U.value S.D.value := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  simp only [le_true,value_add,value_mul,value_sub,value_pow,lit0,lit1,lit2,lit4,lit10,lit80] at h0 h2 h3 h4 h5 h6
  refine ⟨hA,q_of_low h0 ha h1,?_,h3,h4,?_,h6⟩
  · rw [value_frac (by decide)] at h2
    norm_num at h2
    linarith only [h2]
  linarith only [h5]

def cubicTest (x : RatPoint) : Bool :=
  let k := S.k
  let u := S.U
  let p := 1-S.D
  let z := S.A-S.D*frac 1 2
  let a := p*(1+2*k)-u
  let b := u*(1+2*k)-z*(1+2*k)-p*(2*k+k^2)
  let c := p*k^2+(z-u)*(2*k+k^2)
  (0:RatPoint).lt a &&
  (0:RatPoint).lt (3*a+x*b) &&
  (0:RatPoint).lt (3*a+2*x*b+x^2*c) &&
  (0:RatPoint).lt ((p-z*x)*(1+(1-x)*(2*k-k^2*x))-u*(1-x)*(1-k*x)^2)

theorem cubic_ok (x : RatPoint) (h : S.cubicTest x = true) :
    Positive (1-S.D.value) (S.A.value-S.D.value/2) S.k.value S.U.value x.value := by
  simp only [cubicTest,Bool.and_eq_true,lt_true,value_add,value_mul,value_sub,value_pow,
    lit0,lit1,lit2,lit3] at h
  have e : S.D.value * (frac 1 2).value = S.D.value/2 := by
    rw [value_frac (by decide)];push_cast;ring
  rw [e] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end Site
end
end HeatKernel.FirstFoot.Ensemble
