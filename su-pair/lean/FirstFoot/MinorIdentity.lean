/-
The first annulus with the actual three probability laws.
-/
import FirstFoot.LaurentMarked
import FirstFoot.LaurentBalance
import FirstFoot.TripleBalance

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

open Laurent

namespace Motion

variable {n m r : ℕ} {T : ℝ} (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r)
  (ht : 0 < T)

def P : ℤ → ℝ := base ((M.chart_row T ht).toOrderedLift.bits ht (M.first T))

def Q (a : ℝ) : ℤ → ℝ := a • (M.triple Y Z ht).total.mass

def eta (a : ℝ) := a * (M.triple Y Z ht).prob

def weights (T : ℝ) (B : ℤ → ℝ) := weight (M.chart.X T) (M.first T) B

theorem P_zero (M : Motion n (slot+1)) (ht : 0 < T) : M.P ht 0 = 1 :=
  base_zero ((M.chart_row T ht).toOrderedLift.bits_zero ht _)

theorem Q_zero (a : ℝ) : M.Q Y Z ht a 0 = M.eta Y Z ht a := rfl

theorem eta_pos {a : ℝ} (ha : 0 < a) : 0 < M.eta Y Z ht a :=
  mul_pos ha (M.triple Y Z ht).pos

theorem Q_center (a : ℝ) :
    HasSum (fun i => ct (tail (M.chart.X T) (M.first T) i) (M.Q Y Z ht a))
      (-M.eta Y Z ht a * (((M.triple Y Z ht).conditionalH.mean-1)+
        ((M.triple Y Z ht).conditionalV.mean-1))) := by
  let q := M.triple Y Z ht
  have hs : HasSum (fun i => ct (tail (M.chart.X T) (M.first T) i) q.total.mass)
      (q.R.restricted (q.H.plus q.V)) :=
    forward_label (M.chart_row T ht).toOrderedLift ht (M.inside ht) (q.H.plus q.V)
  have he := hs.mul_left a
  rw [q.balance,← mul_assoc,mul_neg] at he
  refine he.congr_fun fun i => ?_
  rw [Q,ct,conv_smul]
  rfl

/-- The coefficient form of the adjacent minor identity. The unknown
test B is the centered D-derivative of P at a fixed tilt. -/
structure MinorIdentity (B : ℤ → ℝ) (a : ℝ) : Prop where
  scale : 0 < a
  zero : B 0 = 0
  test : Summable B
  deriv : Summable (Laurent.D B)
  equality : ∀ k, HasSum (fun i => conv (tail (M.chart.X T) (M.first T) i) B k)
    (M.Q Y Z ht a k - M.P ht k - Laurent.D B k)

namespace MinorIdentity

variable {M : Motion n (slot+1)} {Y : Trajectory m} {Z : Trajectory r}
  {ht : 0 < T} {B g : ℤ → ℝ} {a : ℝ} (h : M.MinorIdentity Y Z ht B a)
include h

theorem relation :
    Laurent.Relation (M.chart.X T) (M.first T) B (M.P ht) (M.Q Y Z ht a) :=
  ⟨h.zero,h.test,h.deriv,base_sum _,(M.triple Y Z ht).total.probability.summable.mul_left a,
    h.equality⟩

theorem total : HasSum (M.weights T B) (1-M.eta Y Z ht a) := by
  have hs := h.relation.total
  rw [M.P_zero ht,M.Q_zero] at hs
  exact hs

theorem regular (hg : Field signedBose (M.chart.X T) (correction g)) :
    HasSum (fun i => M.weights T B i * (g i-1))
      (-M.eta Y Z ht a/2 * (((M.triple Y Z ht).conditionalH.mean-1)+
        ((M.triple Y Z ht).conditionalV.mean-1))) := by
  have hs := h.relation.regular (M.chart_row T ht) ht (M.inside ht) hg
    (base_center (M.chart_row T ht).toOrderedLift ht (M.inside ht)) (M.Q_center Y Z ht a)
  rw [sub_zero,mul_div_right_comm] at hs
  exact hs

end MinorIdentity
end Motion

end
end HeatKernel.FirstFoot
