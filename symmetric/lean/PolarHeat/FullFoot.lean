/-
The two minimizing representatives on the full signed lattice.
-/
import PolarHeat.HalfCell
import PolarHeat.FullSignedSymmetry

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

def gap (n : ℕ) := ((n:ℝ)-1)/(4*n)
def center (f : Fin (n+1) → V) := (1/2-gap n) • f 0 + gap n • ∑ i, f i

lemma gap_range (hn : 2 ≤ n) : gap n ∈ Set.Ioo (0:ℝ) (1/4) := by
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold gap
  have h : 0 < (n:ℝ) := by linarith
  exact ⟨div_pos (by linarith) (by positivity),(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

lemma gap_mul (hn : 2 ≤ n) : n * gap n = ((n:ℝ)-1)/4 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold gap
  field_simp

variable (h : Chart r f)
include h

lemma value (i) : entry r f (center f) i = (if i = 0 then 1/2-gap n else 0)+gap n := by
  simp [entry,center,inner_add_right,real_inner_smul_right,inner_sum,h.dual]

lemma full_cell (hn : 2 ≤ n) : InCell (half f) (center f) ∧
    Nearest (half f) (center f) (halfSum f) := by
  refine h.two_cells (fun i => ?_) ?_
  · rw [value h]
    obtain ⟨hl,hu⟩ := gap_range hn
    split <;> constructor <;> linarith
  simp [value h,sum_add_distrib]
  nlinarith [gap_mul hn]

lemma other_cell (hn : 2 ≤ n) : InCell (half f) (center f - halfSum f) :=
  (full_cell h hn).2.translate

end Full

end
end PolarHeat.ClassicalType
