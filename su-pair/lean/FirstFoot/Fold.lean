/-
The reflection theorem without projection. At any positive maximum of an
order violation, its second derivative is nonnegative. This holds for
arbitrary terminal profiles that respect the proposed order.
-/
import FirstFoot.FoldForce
import FirstFoot.FamilyBarrier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def Folded (n : ℕ) (X : ℤ → ℝ) (a : ℤ) : Prop :=
  AntitoneOn (pairCenter X a) ↑(representatives n a)

/-- An ordered solution with zero initial positions. The fold theorem
applies without specifying initial speeds or the degree of the array. -/
structure Trajectory (n : ℕ) where
  X : ℝ → ℤ → ℝ
  v : ℝ → ℤ → ℝ
  F : ℝ → ℤ → ℝ
  row : ∀ t, 0 < t → OrderedLift n t (X t)
  law : ∀ t, 0 < t → ForceLaw (X t) (F t)
  cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0)
  zero : ∀ i, X 0 i = 0
  velocity : ∀ i t, 0 < t → HasDerivAt (fun s => X s i) (v t i) t
  accel : ∀ i t, 0 < t → HasDerivAt (fun s => v s i) (F t i) t

namespace Trajectory

variable {n : ℕ} (m : Trajectory n)

theorem continuous_center (a i : ℤ) :
    ContinuousOn (fun t => pairCenter (m.X t) a i) (Set.Ici 0) :=
  ((m.cont i).add (m.cont (a-i))).div_const _

theorem velocity_center (a i : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => pairCenter (m.X s) a i) (pairCenter (m.v t) a i) t :=
  ((m.velocity i t ht).fun_add (m.velocity (a-i) t ht)).div_const 2

theorem accel_center (a i : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => pairCenter (m.v s) a i) (pairCenter (m.F t) a i) t :=
  ((m.accel i t ht).fun_add (m.accel (a-i) t ht)).div_const 2

/-- The dynamical reflection principle. Only the initial positions,
terminal ranking and the force law enter into the proof. -/
theorem reflect {a : ℤ} (U : ℤ → ℝ)
    (hu : ∀ i ∈ representatives n a,
      Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (U i)))
    (ho : AntitoneOn U ↑(representatives n a)) {T : ℝ} (hT : 0 < T) :
    Folded n (m.X T) a := by
  let I := representatives n a ×ˢ representatives n a
  let J := I.filter fun p => p.1 ≤ p.2
  let W := fun (Y : ℝ → ℤ → ℝ) (p : ℤ × ℤ) (t : ℝ) =>
    pairCenter (Y t) a p.2 - pairCenter (Y t) a p.1
  have hJ (p : ℤ × ℤ) :
      p ∈ J ↔ (p.1 ∈ representatives n a ∧ p.2 ∈ representatives n a) ∧ p.1 ≤ p.2 := by
    simp only [J, I, mem_filter, mem_product]
  have hend (p) (hp : p ∈ J) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ t in atTop, W m.X p t / t < ε := by
    obtain ⟨⟨hi,hj⟩,hij⟩ := (hJ p).mp hp
    have h := (hu _ hj).sub (hu _ hi)
    have hs := (sub_nonpos.mpr (ho hi hj hij)).trans_lt he
    simpa only [W, sub_div] using h.eventually (eventually_lt_nhds hs)
  have hacc (p) (hp : p ∈ J) (t) (ht : 0 < t) (hpos : 0 < W m.X p t)
      (hmax : ∀ q ∈ J, W m.X q t ≤ W m.X p t) : 0 ≤ W m.F p t := by
    obtain ⟨⟨hi,hj⟩,hij⟩ := (hJ p).mp hp
    have hw : pairCenter (m.X t) a p.1 < pairCenter (m.X t) a p.2 := sub_pos.mp hpos
    have hr : Reversal n (m.X t) a p.1 p.2 := by
      refine ⟨hi,hj,lt_of_le_of_ne hij (fun h => hw.ne (congrArg _ h)),hw.le,?_,?_⟩
      · intro k hk hk'
        have h := hmax (k,p.2) ((hJ _).mpr ⟨⟨hk,hj⟩, hk'⟩)
        simp only [W] at h
        linarith
      · intro k hk hk'
        have h := hmax (p.1,k) ((hJ _).mpr ⟨⟨hi,hk⟩, hk'⟩)
        simp only [W] at h
        linarith
    exact sub_nonneg.mpr (hr.force (m.row t ht) (m.law t ht))
  have h := family_barrier J (W m.X) (W m.v) (W m.F)
    (fun p _ => (m.continuous_center a p.2).sub (m.continuous_center a p.1))
    (fun p _ => by simp [W, pairCenter, m.zero]) hend
    (fun p _ t ht => (m.velocity_center a p.2 t ht).fun_sub (m.velocity_center a p.1 t ht))
    (fun p _ t ht => (m.accel_center a p.2 t ht).fun_sub (m.accel_center a p.1 t ht)) hacc
  intro i hi j hj hij
  exact sub_nonpos.mp (h (i,j) ((hJ _).mpr ⟨⟨hi,hj⟩,hij⟩) T hT)

end Trajectory

namespace Motion

variable {n : ℕ} {edge : ℕ} (m : Motion n edge)

def trajectory : Trajectory n :=
  ⟨m.X,m.v,m.F,fun t h => (m.row t h).toOrderedLift,m.law,m.cont,m.zero,m.velocity,m.accel⟩

theorem continuous_center (a i : ℤ) :
    ContinuousOn (fun t => pairCenter (m.X t) a i) (Set.Ici 0) :=
  m.trajectory.continuous_center a i

theorem velocity_center (a i : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => pairCenter (m.X s) a i) (pairCenter (m.v t) a i) t :=
  m.trajectory.velocity_center a i t ht

theorem accel_center (a i : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => pairCenter (m.v s) a i) (pairCenter (m.F t) a i) t :=
  m.trajectory.accel_center a i t ht

/-- The dynamical reflection principle. Only the initial positions,
terminal ranking and the force law enter into the proof. -/
theorem reflect {a : ℤ} (U : ℤ → ℝ)
    (hu : ∀ i ∈ representatives n a,
      Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (U i)))
    (ho : AntitoneOn U ↑(representatives n a)) {T : ℝ} (hT : 0 < T) :
    Folded n (m.X T) a :=
  m.trajectory.reflect U hu ho hT

end Motion

end
end HeatKernel.FirstFoot
