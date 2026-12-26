/-
The logarithmic correction, the velocity increments and their block signs.
The only geometric hypothesis here is the order of the reflected centers.
-/
import FirstFoot.FieldBlocks

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def bose (x : ℝ) := 1 / (exp x - 1)

def signedBose (x : ℝ) := if 0 ≤ x then bose x else -bose (-x)

theorem bose_pos {x : ℝ} (hx : 0 < x) : 0 < bose x :=
  one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr hx))

theorem bose_anti : AntitoneOn bose (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hx))
    (by linarith only [exp_le_exp.mpr hxy])

@[simp] theorem signedBose_zero : signedBose 0 = 0 := by simp [signedBose, bose]

theorem signedBose_pos {x : ℝ} (hx : 0 < x) : signedBose x = bose x :=
  if_pos hx.le

@[simp] theorem signedBose_neg (x : ℝ) : signedBose (-x) = -signedBose x := by
  rcases lt_trichotomy 0 x with h|h|h
  · simp [signedBose, h.le, h.not_ge]
  · simp [← h]
  · simp [signedBose, h.le, h.not_ge]

theorem boseInteraction : Interaction signedBose := by
  refine ⟨signedBose_neg, ?_⟩
  intro x hx y hy hxy
  rw [signedBose_pos hx, signedBose_pos hy]
  exact bose_anti hx hy hxy

/-- For g as in (7), we use minus the non-affine part. -/
def correction (g : ℤ → ℝ) (i : ℤ) := i + 1/2 - g i

/-- Two families of center inequalities that give (28). -/
structure OrderedBlocks (n : ℕ) (X : ℤ → ℝ) : Prop where
  upper : ∀ i j, i+j+1 = n → i < j → BlockOrder n X i j 1
  lower : ∀ i j, i+j = n → i < j → BlockOrder n X i j (-1)

namespace Motion

variable {n : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {g : ℤ → ℝ}

/-- Deviation of the velocity from its initial value. -/
def u (T : ℝ) (i : ℤ) := m.v T i - baseSpeed n m.turn.val i

/-- The periodic residual in (8) on a natural-number period. -/
def residual (T : ℝ) (g : ℤ → ℝ) (i : ℕ) :=
  m.u T i / 2 + correction g i / n

theorem u_zero (i : ℤ) : m.u 0 i = 0 := by rw [u, m.initial, sub_self]

theorem u_cont (i : ℤ) : ContinuousOn (fun t => m.u t i) (Set.Ici 0) :=
  (m.cont_v i).sub continuousOn_const

theorem du (i : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => m.u s i) (m.F t i) t :=
  (m.accel i t ht).sub_const _

theorem field (t : ℝ) (ht : 0 < t) : Field force (m.X t) (m.F t) := m.law t ht

theorem velocity_sum_mono (I : Finset ℕ) (s : ℝ)
    (h : ∀ t, 0 < t → 0 ≤ s * ∑ i ∈ I, m.F t i) :
    MonotoneOn (fun t => s * ∑ i ∈ I, m.u t i) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => s * ∑ i ∈ I, m.F t i) (convex_Ici _)
    (continuousOn_const.mul (continuousOn_finsetSum I fun i _ => m.u_cont i)) ?_ ?_
  · intro t ht
    have h0 : 0 < t := by rw [interior_Ici] at ht; exact ht
    exact ((HasDerivAt.fun_sum (u := I) (A := fun i t => m.u t i)
      (A' := fun i => m.F t i) fun i _ => m.du i t h0).const_mul s).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact h t ht

theorem velocity_sum (hT : 0 < T) (I : Finset ℕ) (s : ℝ)
    (h : ∀ t, 0 < t → 0 ≤ s * ∑ i ∈ I, m.F t i) :
    0 ≤ s * ∑ i ∈ I, m.u T i := by
  simpa [m.u_zero] using m.velocity_sum_mono I s h Set.self_mem_Ici hT.le hT.le

theorem u_total (hT : 0 < T) : ∑ i ∈ range n, m.u T i = 0 := by
  have he (s : ℝ) := m.velocity_sum hT (range n) s (by
    intro t ht
    rw [(m.field t ht).total forceInteraction (m.row t ht), mul_zero])
  linarith only [he 1, he (-1)]

theorem residual_block (hT : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    {i j : ℕ} {s : ℝ} (hij : i ≤ j) (hj : j ≤ i+n)
    (ho : ∀ t, 0 < t → BlockOrder n (m.X t) i j s) :
    0 ≤ s * ∑ k ∈ Ico i j, m.residual T g k := by
  have hv := m.velocity_sum hT (Ico i j) s fun t ht =>
    (m.field t ht).block forceInteraction (m.row t ht) hij hj (ho t ht)
  have hc := hg.block boseInteraction (m.row T hT) hij hj (ho T hT)
  simp only [residual, sum_add_distrib, div_eq_mul_inv, ← sum_mul, mul_add, ← mul_assoc]
  exact add_nonneg (mul_nonneg hv (by norm_num)) (mul_nonneg hc (by positivity))

theorem blockSigns (hT : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    (ho : ∀ t, 0 < t → OrderedBlocks n (m.X t)) :
    BlockSigns n (m.residual T g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [residual, sum_add_distrib, div_eq_mul_inv, ← sum_mul, m.u_total hT,
      hg.total boseInteraction (m.row T hT), zero_mul, zero_add]
  · intro i j h hij
    simpa using m.residual_block hT hg hij.le (by omega) (s := 1)
      (fun t ht => (ho t ht).upper i j h hij)
  · intro i j h hij
    simpa using m.residual_block hT hg hij.le (by omega) (s := -1)
      (fun t ht => (ho t ht).lower i j h hij)

end Motion

end
end HeatKernel.FirstFoot
