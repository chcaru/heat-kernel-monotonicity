/-
Spacings along the full periodic row. A half row is indexed by h
where n equals either 2 h + 2 or 2 h + 3.
-/
import FirstFoot.SiteField
import Mathlib.Data.Int.SuccPred

open Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def spacing (X : ℤ → ℝ) (i : ℤ) := X i-X (i-1)

def smallGap (h : ℕ) (X : ℤ → ℝ) := spacing X (h+1)

def largeGap (X : ℤ → ℝ) := spacing X 0

variable {n h : ℕ} {T : ℝ} {X : ℤ → ℝ}

theorem OrderedLift.spacing_pos (hr : OrderedLift n T X) (i : ℤ) :
    0 < spacing X i :=
  sub_pos.mpr (hr.strict (by omega))

theorem OrderedLift.spacing_shift (hr : OrderedLift n T X) (i : ℤ) :
    spacing X (i+n) = spacing X i := by
  unfold spacing
  rw [show i+(n:ℤ)-1 = i-1+n by ring,hr.shift,hr.shift]
  ring

theorem OrderedLift.spacing_mod (hr : OrderedLift n T X) (i : ℤ) :
    spacing X (i%n) = spacing X i := by
  have hp : Function.Periodic (spacing X) (n:ℤ) := hr.spacing_shift
  have he := hp.zsmul (i/n) (i%n)
  rw [zsmul_eq_mul,Int.cast_id,show i%(n:ℤ)+i/n*n = i by rw [Int.emod_def]; ring] at he
  exact he.symm

theorem smallGap_eq (h : ℕ) (X : ℤ → ℝ) : smallGap h X = X (h+1)-X h := by
  simp [smallGap,spacing]

theorem largeGap_eq (X : ℤ → ℝ) : largeGap X = X 0-X (-1) := by
  simp [largeGap,spacing]

namespace Motion

variable {edge : ℕ} (m : Motion n edge) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)

include hh

theorem spacing_left (ht : 0 < T) :
    AntitoneOn (spacing (m.X T)) (Icc 0 (h+1 : ℤ)) := by
  refine antitoneOn_of_succ_le ordConnected_Icc ?_
  intro i _ hi hi'
  change i+1 ∈ Icc (0:ℤ) (h+1) at hi'
  change spacing (m.X T) (i+1) ≤ _
  rw [spacing,spacing, add_sub_cancel_right]
  rw [mem_Icc] at hi hi'
  exact m.left_site ht hi.1 (by omega) 1

theorem spacing_right (ht : 0 < T) :
    MonotoneOn (spacing (m.X T)) (Icc (h+1 : ℤ) n) := by
  refine monotoneOn_of_le_succ ordConnected_Icc ?_
  intro i _ hi hi'
  change i+1 ∈ Icc (h+1 :ℤ) n at hi'
  change _ ≤ spacing (m.X T) (i+1)
  rw [spacing,spacing, add_sub_cancel_right]
  rw [mem_Icc] at hi hi'
  exact m.right_site ht (by omega) (by omega) 1

theorem gap_range (ht : 0 < T) (i : ℤ) :
    smallGap h (m.X T) ≤ spacing (m.X T) i ∧ spacing (m.X T) i ≤ largeGap (m.X T) := by
  have hr := m.row T ht
  have h₀ := Int.emod_nonneg i (by omega : (n:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos i (by omega : 0 < (n:ℤ))
  rw [← hr.spacing_mod i]
  rcases le_total (i%n) (h+1) with hi|hi
  · have f := m.spacing_left hh ht
    exact ⟨f ⟨h₀,hi⟩ ⟨by omega,le_rfl⟩ hi, f ⟨le_rfl,by omega⟩ ⟨h₀,hi⟩ h₀⟩
  · have f := m.spacing_right hh ht
    have e : spacing (m.X T) n = largeGap (m.X T) := by
      simpa only [zero_add,largeGap] using hr.spacing_shift 0
    rw [← e]
    exact ⟨f ⟨le_rfl,by omega⟩ ⟨hi,h₁.le⟩ hi, f ⟨hi,h₁.le⟩ ⟨by omega,le_rfl⟩ h₁.le⟩

end Motion

end
end HeatKernel.FirstFoot
