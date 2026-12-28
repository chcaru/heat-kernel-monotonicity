/-
Integer arithmetic for energy and variance bounds, with correctness in the reals.
-/
import ClassicalGroups.StripPrices

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

structure Bill where
  c : RatPoint
  v : RatPoint
  p : RatPoint
  u : RatPoint
  w : RatPoint
  z : RatPoint

namespace Bill
variable {P : Barrier} {B : Bill}

def charges (B : Bill) (F : Strip) (P : Barrier) :=
  decide (14 ≤ F.L) &&
  (((↑F.R:RatPoint)-1)*P.mid.A).le (2*B.c*↑F.R) &&
  ((1:RatPoint).lt B.p && (B.p*F.hi*(↑F.L+1)).le (fixed 9869000 * ↑F.L) &&
    B.p.le (2*B.v*(B.p-1)) ||
    (fixed 5500000).le F.lo &&
    (fixed 520000*F.hi*(↑F.L+1)).le ((2*B.v+1)*↑F.L)) &&
  (0:RatPoint).le B.u &&
  (B.u.le (P.prev.a*P.y) ||
    ((1-P.y)*B.u).le (P.prev.a*P.y-P.prev.D*(1-P.y*frac 1 2)))

def funds (B : Bill) (F : Strip) (P : Barrier) :=
  (0:RatPoint).le B.w &&
  ((F.hi.le 6 &&
    (12*B.w*(1+2*P.mid.q+2*(4*P.mid.q^4+10*P.mid.q^9))*(↑F.L:RatPoint)).le
      (((↑F.L:RatPoint)^2-1)*(6-F.hi))) ||
   ((fixed 5500000).le F.lo && F.hi.le 14 && (0:RatPoint).le B.z && B.z.le (high F.hi) &&
    (1-P.mid.a*P.x).le ((fixed 940000*↑F.L*F.lo*B.z-B.w)*(2*(↑F.L:RatPoint)))))

theorem half_lit : (frac 1 2).value = 1/2 := by rw [value_frac (by decide)];norm_num
theorem b550 : (fixed 5500000).value = 5.5 := by rw [fixed_eq];norm_num
theorem b520 : (fixed 520000).value = 0.52 := by rw [fixed_eq];norm_num
theorem b986 : (fixed 9869000).value = 9.869 := by rw [fixed_eq];norm_num
theorem b940 : (fixed 940000).value = 0.94 := by rw [fixed_eq];norm_num
theorem b497 : (fixed 497000).value = 0.497 := by rw [fixed_eq];norm_num
theorem lit6 : (6:RatPoint).value = 6 := by rw [value_lit];norm_num
theorem lit12 : (12:RatPoint).value = 12 := by rw [value_lit];norm_num

theorem verified (h : Holds F n t) (hp : P.Data n t) (hc : B.charges F P = true)
    (hf : B.funds F P = true) :
    Charges n t B.c.value B.v.value (0.497*B.u.value) B.w.value := by
  simp only [charges,funds,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,le_true,lt_true,
    value_add,value_mul,value_sub,value_pow,value_nat,lit0,lit1,lit2,lit4,lit6,lit10,lit12,lit14,
    b550,b520,b986,b940,half_lit,mul_one_div] at hc hf
  obtain ⟨⟨⟨⟨hl,ha⟩,hv⟩,hu⟩,hw⟩ := hc
  have := h.left
  refine ⟨h.coeff hp.mid.hi ha,h.credit_bound (hv.imp_left and_assoc.mp),h.debit_bound hl hu
    (Sharp.previous (by omega) h.pos hp.prev hp.y hp.yp hu hw),?_,hf.1⟩
  rcases hf.2 with ⟨hh,h1⟩|⟨⟨⟨⟨hh,h1⟩,h2⟩,h3⟩,h4⟩
  · exact h.pole hf.1 hp.mid.kernel hp.mid.small hh h1
  exact h.marked hp.x hp.xp hp.mid.lo hh (h3.trans (high_le F.hi h1)) h2 h4

end Bill

end Strip
end
end HeatKernel.FirstFoot.Ensemble
