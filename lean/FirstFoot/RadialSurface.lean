/-
An unshifted Laurent expansion of the two-turn determinant also off the collision wall.
-/
import FirstFoot.RadialDerivative

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t : ℝ}

def surface (d : ℕ) (v z : ℝ) :=
  prepend (prepend (common d (d+1)) (d+1) v 0) (d+1) z 0

theorem surface_eval (d : ℕ) (v z t x : ℝ) :
    (surface d v z).eval t x = pairDet d (d+1) t x v z 0 0 := by
  rw [trace_eval]
  change minorAt (consecutive (d+2)) (surface d v z) t x = _
  have h : HasLower (prepend (common d (d+1)) (d+1) v 0) (d+1) z 0 :=
    fun _ hh => False.elim (Nat.not_lt_zero _ hh)
  rw [surface,Gaussian.expand _ h,pairDet,pairRows,split]
  apply sum_congr rfl
  intro i _
  rw [main_rows,bank,bank]

def Represents (d : ℕ) (t y s : ℝ) (a : Coeff) : Prop :=
  ∀ x : ℝ, HasSum (fun k : ℤ => exp ((k+(s-1+s*y))*x) * a k)
    ((surface d (s-1) (s*y)).eval t x)

def windingCoeffs (d : ℕ) (ht : 0 < t) (y s : ℝ) := coeff d ht y 0 0 (s-1)

theorem represents (d : ℕ) (ht : 0 < t) (y s : ℝ) :
    Represents d t y s (windingCoeffs d ht y s) := by
  intro x
  have he := represented d ht y 0 0 (s-1) x
  rw [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,curve,add_sub_cancel,
    ← surface_eval] at he
  have hs := ((fast d ht y 0 0 (s-1) x).hasSum).mul_left (exp ((s-1+s*y)*x))
  unfold totalSum at he
  rw [he,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hs
  refine hs.congr_fun fun j => ?_
  rw [windingCoeffs,stretch,← mul_assoc,← exp_add,add_mul,add_comm ((s-1+s*y)*x)]

theorem Represents.recover {y s : ℝ} {a : Coeff} (h : Represents d t y s a) (x : ℝ) :
    HasSum (stretch x a) (exp (-((s-1+s*y)*x))*(surface d (s-1) (s*y)).eval t x) := by
  refine ((h x).mul_left _).congr_fun fun k => ?_
  rw [stretch,← mul_assoc,← exp_add]
  congr 2
  ring

theorem Represents.unique {y s : ℝ} {a b : Coeff}
    (ha : Represents d t y s a) (hb : Represents d t y s b) : a = b := by
  refine determine (c := 0) (fun x => (ha.recover x).summable)
    (fun x => (hb.recover x).summable) fun x => ?_
  simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
    (ha.recover x).tsum_eq,(hb.recover x).tsum_eq]

end Radial

end
end HeatKernel.FirstFoot
