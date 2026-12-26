/-
The difference of counting functions for a reflected array. If two
intervals on the half period have opposite signs, comparing their
original and reflected endpoints puts the two labels in a single fold.
-/
import FirstFoot.SlideChart
import FirstFoot.FlatEnd

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

def signedInterval (u v t : ℝ) :=
  if u < t ∧ t < v then (1:ℝ) else if v < t ∧ t < u then -1 else 0

def count (X : ℤ → ℝ) (a : ℤ) (c t : ℝ) :=
  ∑' i : ℤ, signedInterval (X i-c) (c-X (a-i)) t

namespace Count

variable {n : ℕ} {T c s t : ℝ} {X : ℤ → ℝ} {a : ℤ}

theorem even (X : ℤ → ℝ) (a : ℤ) (c t : ℝ) :
    count X a c (-t) = count X a c t := by
  unfold count
  rw [← (reverseLabel a).tsum_eq (fun i : ℤ => signedInterval (X i-c) (c-X (a-i)) (-t))]
  refine tsum_congr fun i => ?_
  change signedInterval (X (a-i)-c) (c-X (a-(a-i))) (-t) = _
  rw [sub_sub_cancel]
  unfold signedInterval
  split_ifs <;> first | rfl | grind

theorem periodic (hr : OrderedLift n T X) (a : ℤ) (c : ℝ) :
    Function.Periodic (count X a c) (2*T) := by
  intro t
  unfold count
  rw [← (Equiv.addRight (n:ℤ)).tsum_eq
    (fun i : ℤ => signedInterval (X i-c) (c-X (a-i)) (t+2*T))]
  refine tsum_congr fun i => ?_
  change signedInterval (X (i+n)-c) (c-X (a-(i+n))) (t+2*T) = _
  rw [hr.shift,← sub_sub,hr.shift_sub]
  unfold signedInterval
  split_ifs <;> first | rfl | grind

theorem pos (h : 0 < count X a c t) : ∃ i, X i-c < t ∧ t ≤ c-X (a-i) := by
  by_contra! hn
  refine h.not_ge (tsum_nonpos fun i => ?_)
  unfold signedInterval
  split_ifs with h1
  · exact (h1.2.not_gt (hn i h1.1)).elim
  · norm_num
  · norm_num

theorem neg (h : count X a c t < 0) : ∃ i, c-X (a-i) < t ∧ t ≤ X i-c := by
  by_contra! hn
  refine h.not_ge (tsum_nonneg fun i => ?_)
  unfold signedInterval
  split_ifs with h1 h2
  · norm_num
  · exact (h2.2.not_gt (hn i h2.1)).elim
  · norm_num

/-- This uses both reflections and only the order of endpoints.
No assumption that intervals stay in their own period is required. -/
theorem order (hr : OrderedLift n T X) (hf : Folded n X a) (hs : 0 ≤ s) (ht : t ≤ T)
    (hp : 0 < count X a c s) (hn : count X a c t < 0) : t ≤ s := by
  by_contra! h
  obtain ⟨i,hi,hi'⟩ := pos hp
  obtain ⟨j,hj,hj'⟩ := neg hn
  let u := max i (a-i)
  let v := min j (a+n-j)
  have h1 : X u-c ≤ s := by
    unfold u
    rcases le_total i (a-i) with hle|hle
    · rw [max_eq_right hle]
      linarith
    · rw [max_eq_left hle]
      exact hi.le
  have h2 : t ≤ X v-c := by
    unfold v
    rcases le_total j (a+n-j) with hle|hle
    · rw [min_eq_left hle]
      exact hj'
    · rw [min_eq_right hle,show a+(n:ℤ)-j = a-j+n by ring,hr.shift]
      linarith
  have huv : u < v := hr.strict.lt_iff_lt.mp (by linarith only [h1,h2,h])
  have hw := hf.ordered (i := u) (j := v)
    (by unfold u v at *; omega) (by unfold u v at *; omega) huv.le
  unfold u v at hw
  rw [center_inner,hr.center_min] at hw
  unfold pairCenter at hw
  linarith only [hi,hi',hj,hj',hw]

theorem cut (hr : OrderedLift n T X) (hf : Folded n X a) (hT : 0 < T) (c : ℝ) :
    ∃ r ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      (count X a c t < 0 → t ≤ r) ∧ (0 < count X a c t → r ≤ t) := by
  let S := insert (0:ℝ) {t | t ∈ Set.Icc 0 T ∧ count X a c t < 0}
  have h0 : (0:ℝ) ∈ S := Set.mem_insert _ _
  have hu : T ∈ upperBounds S := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with he|h
    · exact he.le.trans hT.le
    · exact h.1.2
  have hb : BddAbove S := ⟨T,hu⟩
  have hs : S.Nonempty := ⟨_,h0⟩
  refine ⟨sSup S,⟨le_csSup hb h0,csSup_le hs (fun _ h => hu h)⟩,?_⟩
  intro t ht
  constructor
  · exact fun hn => le_csSup hb (Set.mem_insert_of_mem _ ⟨ht,hn⟩)
  intro hp
  refine csSup_le hs ?_
  intro u hu
  rcases Set.mem_insert_iff.mp hu with he|h
  · exact he.le.trans ht.1
  exact order hr hf ht.1 h.1.2 hp h.2

end Count

namespace Motion

variable {n : ℕ} (m : Motion n (slot+1)) {T : ℝ}

def first (T : ℝ) := pairCenter (m.chart.X T) 1 1
def halfGap (T : ℝ) := pairRadius (m.chart.X T) 1 1

theorem halfGap_mem (ht : 0 < T) : m.halfGap T ∈ Set.Icc 0 T :=
  (m.chart_row T ht).radius_mem (a := 1) (i := 1) (mem_reps.mpr (by have := m.degree; omega))

theorem lower_count (ht : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ count (m.chart.X T) 1 (m.first T) t ∧
    (0 < count (m.chart.X T) 1 (m.first T) t → m.halfGap T < t) := by
  constructor
  · by_contra! h
    obtain ⟨i,hi,hj⟩ := Count.neg h
    have hc : pairCenter (m.chart.X T) 1 i ≤ m.first T := (m.chart_range ht i).2
    unfold pairCenter at hc
    linarith only [hi,hj,hc]
  intro h
  obtain ⟨i,hi,hj⟩ := Count.pos h
  have he : m.chart.X T 1 - m.first T = m.halfGap T := by
    unfold first halfGap pairCenter pairRadius
    ring
  rcases le_or_gt 1 i with hl|hl
  · have hw := (m.chart_row T ht).strict.monotone hl
    linarith only [he,hw,hi]
  have hw := (m.chart_row T ht).strict.monotone (show 1 ≤ 1-i by omega)
  have hh : 0 < m.halfGap T := by
    unfold halfGap pairRadius
    exact half_pos (sub_pos.mpr ((m.chart_row T ht).strict (by decide)))
  linarith only [he,hw,hj,hh,ht0]

end Motion

end
end HeatKernel.FirstFoot
