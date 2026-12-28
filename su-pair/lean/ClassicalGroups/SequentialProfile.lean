/-
Propagating comparison from a variable-length list. The last site's right boundary is zero.
-/
import ClassicalGroups.SharpCode

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

def first : List Node → RatPoint
  | [] => 0
  | p::_ => p.x

def check (F : Strip) (d : ℕ) : ℕ → RatPoint → List Node → Bool
  | _,_,[] => true
  | i,l,p::u => F.single i d p l (first u) && check F d (i+1) p.x u

def height (u : List Node) (k : ℕ) := first (u.drop k)

theorem major {u : List Node} {l : RatPoint} (h : Holds F n t) (hj : 0 < j)
    (he : j+d = n+k) (hc : F.check d k l u = true) {z : ℝ}
    (hz : 0 < z) (hu : z ≤ 1) (hl : z*l.value ≤ gap (j-1) t) :
    ∀ i : ℕ, z*(height u i).value ≤ gap (j+i) t := by
  induction u generalizing j k l z with
  | nil =>
    intro i
    simp only [height,List.drop_nil,first,lit0,mul_zero]
    exact (gap_range (by omega) h.pos).1.le
  | cons p u ih =>
    rw [check,Bool.and_eq_true] at hc
    obtain ⟨hp,hx⟩ := single_ok h hj he hc.1
    have hi (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) (he' : w*p.x.value ≤ gap j t) :=
      ih (j:=j+1) (k:=k+1) (l:=p.x) (by omega) (by omega) hc.2 hw hw'
        (by simpa using he')
    have h0 : z*p.x.value ≤ gap j t := by
      by_contra! hg
      let w := gap j t / p.x.value
      have hw : 0 < w := div_pos (gap_range hj h.pos).1 hp
      have hw' : w ≤ z := (div_le_iff₀ hp).mpr hg.le
      have hq : w*p.x.value = gap j t := div_mul_cancel₀ _ hp.ne'
      refine hx w hw (hw'.trans hu) hq.symm ?_ ?_
      · rcases le_total 0 l.value with hb|hb
        · exact (mul_le_mul_of_nonneg_right hw' hb).trans hl
        have h1 : 0 ≤ gap (j-1) t := by
          rcases eq_or_ne (j-1) 0 with hh|hh
          · simp [hh,gap,ratio,H_eq h.pos,L_empty h.pos]
          exact (gap_range (Nat.pos_of_ne_zero hh) h.pos).1.le
        exact (mul_nonpos_of_nonneg_of_nonpos hw.le hb).trans h1
      simpa [height] using hi w hw (hw'.trans hu) hq.le 0
    rintro (_|i)
    · simpa [height,first] using h0
    simpa [height,add_assoc,add_comm,add_left_comm] using hi z hz hu h0 i

end Strip
end
end HeatKernel.FirstFoot.Ensemble
