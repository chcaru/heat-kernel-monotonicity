/-
Partial sums along a simply laced chain are the vertices of a regular simplex.
-/
import PolarHeat.SimpleGram

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

def partials (v : ℕ → V) (i : ℕ) := ∑ k ∈ range i, v k

omit [InnerProductSpace ℝ V] in
theorem partials_succ (v : ℕ → V) (i : ℕ) : partials v (i+1) = partials v i + v i :=
  sum_range_succ v i

omit [InnerProductSpace ℝ V] in
theorem partials_zero (v : ℕ → V) : partials v 0 = 0 := by simp [partials]

def delta {A : Type} [DecidableEq A] (i j : A) : ℝ := if i = j then 1 else 0

theorem delta_sym {A : Type} [DecidableEq A] (i j : A) : delta i j = delta j i := by
  simp [delta,eq_comm]

namespace Plain
variable (h : Plain R q n v) (f : Frame R q) (he : ‖v 0‖^2 = 2*ρ)
include h f he

theorem edge_pair (hi : i ≤ n) (hj : j ≤ n+1) :
    ⟪v i,partials v j⟫ = ρ * (delta (i+1) j - delta i j + delta i 0) := by
  induction j with
  | zero => simp [partials_zero,delta]
  | succ j ih =>
    rw [partials_succ,inner_add_right,ih (by omega),h.gram f he hi (by omega)]
    have hd : (if i = j then 2*ρ else if i+1=j ∨ j+1=i then -ρ else 0) =
        ρ * (delta (i+1) (j+1) - delta i (j+1) - delta (i+1) j + delta i j) := by
      unfold delta
      split_ifs <;> first | omega | ring
    rw [hd]
    ring

theorem point_pair (hi : i ≤ n+1) (hj : j ≤ n+1) :
    ⟪partials v i,partials v j⟫ =
      ρ * (delta i j - delta 0 j - delta i 0 + 1) := by
  induction i with
  | zero => simp [partials_zero,delta]
  | succ i ih =>
    rw [partials_succ,inner_add_left,ih (by omega),h.edge_pair f he (by omega) hj]
    rw [show delta (i+1) 0 = 0 by simp [delta]]
    ring

end Plain

end
end PolarHeat.Dynkin
