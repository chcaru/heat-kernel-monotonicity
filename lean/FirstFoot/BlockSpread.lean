/-
Retain the nearest image in a comparison of two periodized fields.
-/
import FirstFoot.Spacing

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

variable {n i j : ℕ} {T : ℝ} {X H : ℤ → ℝ} {K : ℝ → ℝ}

theorem wrapped_spread (hk : Interaction K) (ht : 0 < 2*T) {x y : ℝ}
    (hx : 0 < x) (hy : y < 2*T) (hxy : x ≤ y)
    (hxs : Summable fun k : ℤ => K (x+k*(2*T)))
    (hys : Summable fun k : ℤ => K (y+k*(2*T))) :
    K x-K y ≤ wrapped T K x-wrapped T K y := by
  have he := hxs.hasSum.sub hys.hasSum
  have hh (k : ℤ) : K (y+k*(2*T)) ≤ K (x+k*(2*T)) := by
    rcases le_or_gt 0 k with h | h
    · have hp : 0 ≤ k*(2*T) := mul_nonneg (by exact_mod_cast h) ht.le
      exact hk.anti (show 0 < x+k*(2*T) by linarith) (show 0 < y+k*(2*T) by linarith)
        (by linarith)
    · have h1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hp := mul_le_mul_of_nonneg_right h1 ht.le
      have ha := hk.anti (show 0 < -(y+k*(2*T)) by linarith)
        (show 0 < -(x+k*(2*T)) by linarith) (by linarith)
      rwa [hk.odd, hk.odd, neg_le_neg_iff] at ha
  have hl := he.summable.le_tsum 0 (fun k _ => sub_nonneg.mpr (hh k))
  rw [he.tsum_eq] at hl
  simpa [wrapped] using hl

theorem OrderedLift.spacing_lt {i : ℤ} (hr : OrderedLift n T X) (hn : 2 ≤ n) :
    spacing X i < 2*T := by
  have h := hr.strict (show i < i-1+n by omega)
  rw [hr.shift] at h
  unfold spacing
  linarith only [h]

theorem BlockOrder.edges (hb : BlockOrder n X i j 1) (hij : i < j)
    (hj : j < i+n) :
    spacing X j ≤ spacing X i := by
  have he := hb (j-1) (mem_Ico.mpr ⟨by omega,by omega⟩) j (mem_Ico.mpr ⟨le_rfl,hj⟩)
  rw [show (i:ℤ)+j-1-j = i-1 by ring,show (i:ℤ)+j-1-↑(j-1:ℕ) = i by omega,
    show (↑(j-1:ℕ):ℤ) = (j:ℤ)-1 by omega] at he
  unfold spacing
  linarith only [he]

theorem Field.edge_spread (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X)
    (hij : i < j) (hj : j < i+n) (hb : BlockOrder n X i j 1) :
    K (spacing X j) - K (spacing X i) ≤
      wrapped T K (X j-X ↑(j-1:ℕ)) + wrapped T K (X ↑(i+n-1:ℕ)-X i) := by
  have hn := hr.degree
  rw [show (↑(j-1:ℕ):ℤ) = (j:ℤ)-1 by omega,
    show (↑(i+n-1:ℕ):ℤ) = (i:ℤ)-1+n by omega,hr.shift,
    show X (i-1:ℤ)+2*T-X i = -(X i-X (i-1))+2*T by ring,wrapped_shift,wrapped_neg hk,
    ← sub_eq_add_neg]
  exact wrapped_spread hk hr.period_pos (hr.spacing_pos _) (hr.spacing_lt (by omega))
    (hb.edges hij hj) (h.series hr _ _) (h.series hr _ _)

end
end HeatKernel.FirstFoot
