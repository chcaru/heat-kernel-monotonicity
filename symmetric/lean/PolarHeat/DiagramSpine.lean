/-
A path obtained by joining two arms at their common origin has no chords.
-/
import PolarHeat.ArmCover

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

/-- A path is indexed by 0 through n, with n edges. -/
structure Spine (n : ℕ) (p : ℕ → A) : Prop where
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  skip : ∀ i j, i+1 < j → j ≤ n → G.w (p i) (p j) = 0

def paste (n : ℕ) (p r : ℕ → A) (i : ℕ) := if i ≤ n then p (n-i) else r (i-n)

variable {G} {n m i j : ℕ} {p r : ℕ → A}
namespace Arm
variable (h : G.Arm a b n p)
include h

theorem spine : G.Spine n p := ⟨h.step,fun _ _ => h.skip⟩

omit h [Fintype A] in
theorem left (p r : ℕ → A) (hi : i ≤ n) : paste n p r i = p (n-i) := by simp [paste,hi]

theorem right (k : G.Arm a c m r) (hi : n ≤ i) : paste n p r i = r (i-n) := by
  rcases hi.eq_or_lt with rfl|e
  · simp [paste,h.start,k.start]
  simp [paste,not_le.mpr e]

theorem join (k : G.Arm a c m r) (hne : b ≠ c) : G.Spine (n+m) (paste n p r) := by
  constructor
  · intro i hi
    by_cases he : i < n
    · rw [left p r he.le,left p r he]
      have h1 := (h.step (n-(i+1)) (by omega)).flip
      rwa [show n-(i+1)+1 = n-i by omega] at h1
    rw [h.right k (by omega),h.right k (by omega),show i+1-n = i-n+1 by omega]
    exact k.step _ (by omega)
  intro i j hi hj
  by_cases le : j ≤ n
  · rw [left p r (by omega),left p r le,G.sym]
    exact h.skip (by omega) (by omega)
  by_cases ge : n ≤ i
  · rw [h.right k ge,h.right k (by omega)]
    exact k.skip (by omega) (by omega)
  rw [left p r (by omega),h.right k (by omega)]
  exact h.cross k hne (by omega) (by omega) (by omega) (by omega)

end Arm

end Graph

end
end PolarHeat.Dynkin
