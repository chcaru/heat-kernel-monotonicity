/-
Consequences of the uniform reflection theorem for the block comparison.
The two families of blocks use the folds at (n-2)/2 and -1/2.
-/
import FirstFoot.AllFolds
import FirstFoot.Residual
import FirstFoot.GapLength

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ} {a i j : ℤ}

theorem Folded.ordered (h : Folded n X a)
    (hi : a ≤ 2*i ∧ 2*i ≤ a+n) (hj : a ≤ 2*j ∧ 2*j ≤ a+n) (hij : i ≤ j) :
    pairCenter X a j ≤ pairCenter X a i :=
  h (mem_reps.mpr hi) (mem_reps.mpr hj) hij

theorem OrderedLift.center_opposite (hr : OrderedLift n T X) (a i : ℤ) :
    pairCenter X a (a+n-i) = pairCenter X a i := by
  rw [show a+(n:ℤ)-i = a-i+n by ring, hr.center_shift, center_reflect]

theorem OrderedLift.center_minus (hr : OrderedLift n T X) (a i : ℤ) :
    pairCenter X a (i-n) = pairCenter X a i := by
  simpa using (hr.center_shift a (i-n)).symm

theorem OrderedLift.center_min (hr : OrderedLift n T X) (a i : ℤ) :
    pairCenter X a (min i (a+n-i)) = pairCenter X a i := by
  rcases le_total i (a+n-i) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hr.center_opposite]

theorem OrderedLift.center_max (hr : OrderedLift n T X) (a i : ℤ) :
    pairCenter X a (max (i-n) (a+n-i)) = pairCenter X a i := by
  rcases le_total (i-n) (a+n-i) with h|h
  · rw [max_eq_right h, hr.center_opposite]
  · rw [max_eq_left h, hr.center_minus]

theorem center_inner (X : ℤ → ℝ) (a i : ℤ) :
    pairCenter X a (max i (a-i)) = pairCenter X a i := by
  rcases le_total i (a-i) with h|h
  · rw [max_eq_right h, center_reflect]
  · rw [max_eq_left h]

theorem PeriodRow.orderedBlocks (hr : PeriodRow n T X)
    (hu : Folded n X (n-2)) (hl : Folded n X (-1)) :
    OrderedBlocks n X := by
  constructor
  · intro i j hij h k hk l hl'
    rw [mem_Ico] at hk hl'
    have hcmp := hu.ordered (i := max (k:ℤ) (n-2-k)) (j := min (l:ℤ) (n-2+n-l))
      (by omega) (by omega) (by omega)
    rw [center_inner, hr.center_min] at hcmp
    rw [show (i:ℤ)+j-1 = n-2 by omega]
    unfold pairCenter at hcmp
    linarith
  · intro i j hij h k hk l hl'
    rw [mem_Ico] at hk hl'
    have hcmp := hl.ordered (i := max ((l:ℤ)-n) (-1+n-l)) (j := min (k:ℤ) (-1+n-k))
      (by omega) (by omega) (by omega)
    rw [hr.center_max, hr.center_min] at hcmp
    rw [show (i:ℤ)+j-1-l = -1-l+n by omega, show (i:ℤ)+j-1-k = -1-k+n by omega,
        hr.shift, hr.shift]
    unfold pairCenter at hcmp
    linarith

theorem PeriodRow.outer (hr : PeriodRow n T X)
    (hu : Folded n X (n-2)) (hl : Folded n X (-1)) : OuterGaps X := by
  have hn := hr.degree
  constructor
  · have h := hl.ordered (i := 0) (j := 1) (by omega) (by omega) (by omega)
    norm_num [pairCenter] at h
    unfold gap
    linarith
  · have h := hu.ordered (i := n-2) (j := n-1) (by omega) (by omega) (by omega)
    unfold pairCenter at h
    rw [sub_self, show (n:ℤ)-2-(n-1) = -1 by ring, hr.end_one, hr.end_two] at h
    linarith

theorem OrderedLift.center_mod (hr : OrderedLift n T X) (a i : ℤ) :
    pairCenter X a (i%n) = pairCenter X a i := by
  have hp : Function.Periodic (pairCenter X a) (n:ℤ) := hr.center_shift a
  have he := hp.zsmul (i/n) (i%n)
  rw [zsmul_eq_mul, Int.cast_id, mul_comm (i/(n:ℤ)), show i % (n:ℤ)+n*(i/n) = i by rw [Int.emod_def]; ring] at he
  exact he.symm

theorem PeriodRow.sites (hr : PeriodRow n T X)
    (hu : Folded n X (n-2)) (hl : Folded n X (-1)) :
    Sites n T (fun i : ℕ => X i) := by
  refine hr.toSites (hr.outer hu hl) ?_
  intro i
  have hn : 0 < (n:ℤ) := by have := hr.degree; omega
  have hi := Int.emod_nonneg i hn.ne'
  have hi' := Int.emod_lt_of_pos i hn
  have hm := hl.ordered (i := 0) (j := min (i%n) (-1+n-i%n))
    (by omega) (by omega) (by omega)
  rw [hr.center_min, hr.center_mod] at hm
  simp only [pairCenter, sub_zero] at hm
  linarith

namespace Motion

variable {edge : ℕ} (m : Motion n edge)

theorem outerOrder : m.OuterOrder := by
  intro t ht
  have hn := m.degree
  exact (m.row t ht).outer (m.folded (by omega) le_rfl ht) (m.folded le_rfl (by omega) ht)

theorem ordered (t : ℝ) (ht : 0 < t) : OrderedBlocks n (m.X t) := by
  have hn := m.degree
  exact (m.row t ht).orderedBlocks (m.folded (by omega) le_rfl ht) (m.folded le_rfl (by omega) ht)

theorem sites (hT : 0 < T) : Sites n T (fun i : ℕ => m.X T i) := by
  have hn := m.degree
  exact (m.row T hT).sites (m.folded (by omega) le_rfl hT) (m.folded le_rfl (by omega) hT)

theorem signs {g : ℤ → ℝ} (hT : 0 < T) (hg : Field signedBose (m.X T) (correction g)) :
    BlockSigns n (m.residual T g) :=
  m.blockSigns hT hg m.ordered

theorem degree_four (hT : 0 < T) (h : spanGap n (m.X T) < gap (m.X T)) : n = 4 :=
  m.no_interior m.outerOrder hT h

theorem four_bounds (m4 : Motion 4) (hT : 0 < T) :
    GapBounds (spanGap 4 (m4.X T)) (gap (m4.X T)) := by
  have h := (m4.folded (a := 2) (by decide) (by decide) hT).ordered
    (i := 1) (j := 2) (by decide) (by decide) (by decide)
  norm_num [pairCenter] at h
  apply m4.gapBounds m4.outerOrder hT
  norm_num [gap, spanGap]
  linarith

end Motion

end
end HeatKernel.FirstFoot
