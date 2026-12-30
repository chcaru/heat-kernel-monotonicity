/-
Exact leading amplitude ratio and its strict comparisons.
-/
import PolarHeat.CyclicTriangleLog

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

theorem Data.weight_ratio (d : Data r m e R L) (hij : i ≠ j) :
    let q := triangle e i j
    let b := ((n:ℝ)-1)*(((n:ℝ)-1)/((n:ℝ)+1))^(n-2)
    amp R (q-e i) / amp R q = b ^ (m/2) ∧ 1 < b ∧
      1 < b ^ (m/2) ∧ 2/((n:ℝ)-1) < 1 := by
  intro q b
  have hn := d.rank
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hb : 0 < b := by unfold b; positivity
  have h1 : 1 < b := by
    rw [← Real.log_pos_iff hb.le,show log b = _ from (triangle_log hn).symm]
    exact triangle_gain hn
  refine ⟨?_,h1,one_lt_rpow h1 (half_pos d.mult),(div_lt_one hp).mpr (by linarith)⟩
  have ht := d.change (triangle e i j) i
  rw [d.gap_value hij,triangle_log hn] at ht
  rw [amp,amp,← exp_sub,rpow_def_of_pos hb]
  congr 1
  unfold q b
  linarith

end
end PolarHeat.TypeA
