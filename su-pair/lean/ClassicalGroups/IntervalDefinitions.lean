/-
Interpret fixed-point intervals and prove directed rounding for division.
-/
import ClassicalGroups.ScoreLower
import ClassicalGroups.IntervalInstructions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

def Covers (a : Box) (x : ℝ) := (a.lo:ℝ) ≤ x*radix ∧ x*radix ≤ a.hi

theorem radix_pos : (0:ℝ) < radix := by unfold radix;positivity

theorem bounds {l u : ℤ} {d : ℕ} (hd : 0 < d)
    (ha : (l:ℝ) ≤ x*d) (hb : x*d ≤ u) : ((l/d:ℤ):ℝ) ≤ x ∧ x ≤ ((-(-u/d):ℤ):ℝ) := by
  have hp : (0:ℤ) < d := by exact_mod_cast hd
  refine ⟨(floor_le hp).trans ?_,?_⟩
  · rw [Int.cast_natCast,div_le_iff₀ (by positivity)]
    exact ha
  rw [Int.cast_neg,le_neg]
  refine (floor_le hp).trans ?_
  rw [Int.cast_neg,Int.cast_natCast,div_le_iff₀ (by positivity),neg_mul,neg_le_neg_iff]
  exact hb

theorem pt_ok (v : ℤ) : Covers (pt v) v := by simp [Covers,pt]
theorem point (k : ℕ) : Covers (pt k) k := by simpa using pt_ok k
theorem zero : Covers (pt 0) 0 := by simpa using pt_ok 0
theorem one : Covers (pt 1) 1 := by simpa using pt_ok 1

namespace Covers

theorem add (ha : Covers a x) (hb : Covers b y) : Covers (a+b) (x+y) := by
  change Covers (Box.plus a b) _
  simp only [Covers,Box.plus,Int.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem neg (h : Covers a x) : Covers (-a) (-x) := by
  change Covers (Box.opposite a) _
  simp only [Covers,Box.opposite,Int.cast_neg,neg_mul,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem sub (ha : Covers a x) (hb : Covers b y) : Covers (a-b) (x-y) := by
  rw [sub_eq_add_neg];exact ha.add hb.neg

theorem divide (ha : Covers a x) (hd : 0 < k) : Covers (a.divide k) (x/k) := by
  have e : x/k*radix*k = x*radix := by field_simp
  exact bounds hd (e.symm ▸ ha.1) (e.symm ▸ ha.2)

theorem gt (ha : Covers a x) (hl : 0 < a.lo) : 0 < x := by
  have hi : (0:ℝ) < a.lo := by exact_mod_cast hl
  exact pos_of_mul_pos_left (hi.trans_le ha.1) radix_pos.le

theorem lt (ha : Covers a x) (hu : a.hi < 0) : x < 0 := by
  have hi : (a.hi:ℝ) < 0 := by exact_mod_cast hu
  exact neg_of_mul_neg_left (ha.2.trans_lt hi) radix_pos.le

end Covers
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
