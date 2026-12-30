/-
The contracted derivative in B3 and the cancellation of the entire wall shift.
-/
import PolarHeat.SignedStratum
import PolarHeat.StratumEarly

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Stratum Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ}

variable {n : ℕ} {f : Fin (n+1) → V} {i j : Fin (n+1)} {r s l m : ℝ}

variable [FiniteDimensional ℝ V]

open Triple
variable {w : Fin 3 → V}
    (a : Data (n := 2) r 2 0 1 w R L)
    (h : StarFlow R G)
include a h

theorem Data.corrected_limit :
    Tendsto (fun z : ℝ => D (direction w 1 2) (Riemann.correction R G) (z • point w 1 2))
      (𝓝[<] (1:ℝ)) (𝓝 (Triple.coefficient / r)) := by
  have he := a.continuity one_pos le_rfl
  rw [one_smul] at he
  have ht : Tendsto (fun z : ℝ => z • point w 1 2) (𝓝[<] 1) (𝓝 (point w 1 2)) := by
    simpa using! ((continuous_id.smul continuous_const :
      Continuous fun z : ℝ => z • point w 1 2).continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
  rw [← a.coefficient]
  refine (he.tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with z hz hp
  exact (a.along_on_ray h.central.toSimple h.transport hp hz).symm

theorem Data.cancelled (e : Line R (point w 1 2) (direction w 1 2))
    (p : Formula R G (point w 1 2) (direction w 1 2)) :
    Early G (point w 1 2) (direction w 1 2) := by
  refine p.early h e (a.toChart.perpendicular (by decide) (by decide) (by decide))
    (.inr ⟨Triple.coefficient / r,?_,a.corrected_limit h⟩)
  rw [e.zero_shift a.parallel]
  exact (div_pos Triple.sign a.positive).ne'
end
end PolarHeat.ClassicalType
