/-
Reading a coefficient block from a residue gives the corresponding real polynomial at every argument.
-/
import ClassicalGroups.DigitBlock

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {ι : Type} {u : Finset ι} {a : ι → ℤ} {d e : ι → ℕ} {b v : ℤ}

def slot (u : Finset ι) (a : ι → ℤ) (d e : ι → ℕ) (k i : ℕ) :=
  ∑ x ∈ u, if e x = k ∧ d x = i then a x else 0

theorem slot_bound (d e : ι → ℕ) (k i : ℕ) :
    |slot u a d e k i| ≤ ∑ x ∈ u, |a x| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  split
  · exact le_rfl
  simp

theorem slot_sum {R : Type} [CommRing R] (x : R) (hd : ∀ i ∈ u, d i < n) :
    ∑ j ∈ range n, (slot u a d e k j:R)*x^j =
      ∑ i ∈ u, if e i = k then (a i:R)*x^(d i) else 0 := by
  simp only [slot,Int.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (d i) (mem_range.mpr (hd _ hi))]
  · by_cases h : e i = k <;> simp [h]
  intro j _ hj
  simp [Ne.symm hj]

theorem read {c : Coeffs} (hb : 0 < b) (hm : 2*(∑ i ∈ u, |a i|) < b)
    (hd : ∀ i ∈ u, d i < n)
    (he : (∑ i ∈ u, a i*b^(e i*n+d i)) ≡ v [ZMOD b^(k*n+n)])
    (hc : c.length ≤ n) (hs : bounded b c = true)
    (hx : (v+b^(k*n)/2)/b^(k*n) ≡ code b c [ZMOD b^n]) (x : ℝ) :
    ∑ i ∈ u, (if e i = k then (a i:ℝ)*x^(d i) else 0) = atReal x c := by
  rw [← slot_sum x hd]
  refine recover hb hc hs (fun i _ => by linarith only [hm,slot_bound (u:=u) (a:=a) d e k i]) ?_ x
  refine Int.ModEq.trans ?_ ((cut hb hm he).symm.trans hx)
  have hh := slot_sum (a:=a) (e:=e) (k:=k) b hd
  simp only [Int.cast_id] at hh
  rw [hh]
  apply Int.ModEq.sum
  intro i hi
  have h := hd i hi
  rw [block]
  rcases lt_trichotomy (e i) k with h1|h1|h1
  · have h2 := Nat.mul_le_mul_right n (show e i+1 ≤ k from h1)
    rw [Nat.succ_mul] at h2
    simp [h1.ne,show ¬ k*n ≤ e i*n+d i by omega]
  · simp [h1,h]
  have h2 := Nat.mul_le_mul_right n (show k+1 ≤ e i from h1)
  rw [Nat.succ_mul] at h2
  simp [h1.ne',show ¬ e i*n+d i < k*n+n by omega]
end
end HeatKernel.FirstFoot.CentralCheck
