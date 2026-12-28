/-
Simultaneous determinants with a variable last column, reduced modulo a power of two.
-/
import ClassicalGroups.Pivot

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

abbrev Table := ℕ → ℕ → ℕ

def invTrial (a w : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let b := invTrial a w d
    let u := 2^(min w (2^(d+1)))
    (b * (u+2 - (a % u*b)%u))%u

def invAt (a w : ℕ) := invTrial a w 25

def reduce (w : ℕ) (a : Table) (i j : ℕ) :=
  (a (i+1) (j+1) + 2^w -
    (a (i+1) 0 * ((invAt (a 0 0) w * a 0 (j+1)) % 2^w)) % 2^w) % 2^w

def solved (w : ℕ) : ℕ → Table → Bool
  | 0, _ => true
  | n+1, a => decide ((a 0 0 * invAt (a 0 0) w) % 2^w = 1) && solved w n (reduce w a)

def evaluate (w h : ℕ) : ℕ → Table → ℕ
  | 0, a => a 0 h % 2^w
  | n+1, a => (a 0 0 * evaluate w h n (reduce w a)) % 2^w

def last (m h j : ℕ) := if j = m then m+h else j

def tableMatrix (w m h : ℕ) (a : Table) : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod (2^w)) :=
  Matrix.of fun i j => (a i.val (last m h j.val) : ZMod (2^w))

theorem reduce_eq (a : Table) :
    (reduce w a i j : ZMod (2^w)) = (a (i+1) (j+1) : ZMod (2^w)) -
      a (i+1) 0 * ((invAt (a 0 0) w : ZMod (2^w)) * a 0 (j+1)) := by
  have hm := Nat.mod_lt (a (i+1) 0 * ((invAt (a 0 0) w * a 0 (j+1)) % 2^w))
    (show 0 < 2^w by positivity)
  rw [reduce,ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero,
    ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_mul]

theorem evaluate_eq {a : Table} {h : ℕ} (ha : solved w m a = true) :
    (evaluate w h m a : ZMod (2^w)) = (tableMatrix w m h a).det := by
  induction m generalizing a with
  | zero => rw [evaluate,ZMod.natCast_mod,Matrix.det_fin_one];simp [tableMatrix,last]
  | succ m ih =>
    rw [solved,Bool.and_eq_true,decide_eq_true_eq] at ha
    have hp : tableMatrix w (m+1) h a 0 0 * invAt (a 0 0) w = 1 := by
      change (a 0 0:ZMod (2^w))*_ = _
      rw [← Nat.cast_mul,← ZMod.natCast_mod,ha.1,Nat.cast_one]
    rw [evaluate,ZMod.natCast_mod,Nat.cast_mul,ih ha.2,pivot _ _ hp]
    congr 2
    ext i j
    simp only [tableMatrix,Matrix.of_apply,Fin.val_succ,Fin.val_zero,reduce_eq]
    rw [show last (m+1) h 0 = 0 by simp [last],
      show last (m+1) h (j.val+1) = last m h j.val+1 by unfold last;split_ifs <;> omega]
end
end HeatKernel.FirstFoot.CentralCheck
