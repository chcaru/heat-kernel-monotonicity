/-
Matched runs of sources along the two open half periods.
-/
import FirstFoot.HalfEquation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}
def run (p u : ℕ) (T : ℝ) (X : ℤ → ℝ) (x : ℝ) :=
  ∑ l ∈ range p, duo T x (X (↑(l+u:ℕ)))

variable {p u v : ℕ}

theorem run_le (a : Sym n T X) (b : Sym m T Y)
    (hx : p+u ≤ n/2) (hy : p+v ≤ m/2) (hi : i < p)
    (he : X (↑(i+u:ℕ)) ≤ Y (↑(i+v:ℕ)))
    (hm : ∀ l : ℕ, l < p → Y (↑(l+v:ℕ))-X (↑(l+u:ℕ)) ≤
      Y (↑(i+v:ℕ))-X (↑(i+u:ℕ))) :
    run p u T X (X (↑(i+u:ℕ))) ≤ run p v T Y (Y (↑(i+v:ℕ))) := by
  refine sum_le_sum fun l hl => ?_
  rw [mem_range] at hl
  refine matched (a.pos _) he (b.below (by omega)) (a.pos _) (a.below (by omega)).le
    (b.pos _) (b.below (by omega)).le ?_ (hm l hl)
  rcases lt_trichotomy l i with h|rfl|h
  · exact Or.inl ⟨a.row.strict (by omega),b.row.strict (by omega)⟩
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  exact Or.inr (Or.inl ⟨a.row.strict (by omega),b.row.strict (by omega)⟩)

theorem at_left (p : ℕ) (T : ℝ) (X : ℤ → ℝ) (x : ℝ) :
    run p 0 T X x = core p T X x := rfl

theorem next (p : ℕ) (T : ℝ) (X : ℤ → ℝ) (x : ℝ) :
    core (p+1) T X x = core p T X x + duo T x (X p) := sum_range_succ _ _

theorem start (p : ℕ) (T : ℝ) (X : ℤ → ℝ) (x : ℝ) :
    core (p+1) T X x = run p 1 T X x + duo T x (X 0) := by
  rw [core,sum_range_succ',Nat.cast_zero]
  rfl

end Interlace

end
end HeatKernel.FirstFoot
