/-
Subtract the empty partition and both one-box columns before estimating the negative response.
-/
import ClassicalGroups.SmallPeak

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

def oneBox (j : Fin n) : Counts n := fun k => if k = j then 1 else 0

theorem one_cost (j : Fin n) : boxes (oneBox j) = hgt j := by
  simp [boxes,oneBox,ite_mul]

theorem one_ticket (b u : ℝ) (j : Fin n) : parts b u (oneBox j) = q n b u j.val := by
  simp [parts,oneBox]

def credit (b u : ℝ) (i j : Fin n) (g : Counts n) :=
  (if g = 0 then (1:ℝ) else 0) +
  (if g = oneBox i then q n b u i.val else 0) +
  (if g = oneBox j then q n b u j.val else 0)

theorem credit_sum (b u : ℝ) (i j : Fin n) :
    HasSum (credit b u i j) (1+q n b u i.val+q n b u j.val) :=
  ((hasSum_ite_eq 0 (1:ℝ)).add (hasSum_ite_eq (oneBox i) (q n b u i.val))).add
    (hasSum_ite_eq (oneBox j) (q n b u j.val))

variable {i j : Fin n}

theorem credit_le (b u : ℝ) (hij : i ≠ j) (g : Counts n) :
    credit b u i j g ≤ parts b u g := by
  have hn (k : Fin n) : (0:Counts n) ≠ oneBox k := by
    intro e
    simpa [oneBox] using congrFun e k
  have he : oneBox i ≠ oneBox j := by
    intro e
    simpa [oneBox,hij] using congrFun e i
  by_cases h : g = 0
  · simp [h,credit,hn,parts]
  by_cases ha : g = oneBox i
  · rw [credit,if_neg h,if_pos ha,if_neg (ha ▸ he),ha,one_ticket]
    simp
  by_cases hb : g = oneBox j
  · rw [credit,if_neg h,if_neg ha,if_pos hb,hb,one_ticket]
    simp
  simpa only [credit,if_neg h,if_neg ha,if_neg hb,add_zero] using parts_nonneg b u g

theorem credit_zero (b u : ℝ) (hi : hgt i = 1) (hj : hgt j = 1)
    {g : Counts n} (h : 2 ≤ boxes g) : credit b u i j g = 0 := by
  have h0 : g ≠ 0 := by intro e;simp [boxes,e] at h
  have h1 : g ≠ oneBox i := by intro e;simp [e,one_cost,hi] at h
  have h2 : g ≠ oneBox j := by intro e;simp [e,one_cost,hj] at h
  simp [credit,h0,h1,h2]
end
end HeatKernel.FirstFoot.LateTime.Finite
