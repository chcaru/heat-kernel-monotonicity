/-
The oriented three-plane Grassmannian in dimension eight, from the off-cut expansion and weak local equation. All singular derivative and cancellation steps are internal.
-/
import PolarHeat.ApproachCorrection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

/-- The ordinary differentiated interior expansion through the first
transport coefficient. The limit is joint on the open star. -/
def InteriorCorrection (R : ι → Factor V) (G : ℝ → V → ℝ) : Prop :=
  ∃ A : V → ℝ, TransportInput R A ∧ ∀ x, Star R x → ∀ v, Tendsto
    (fun z : ℝ × V => (Face.drift G v z - ampSlope R z.2 v)/z.1)
    (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (D v A x))

theorem Data.grassmannian (h : Data (n := 2) r 2 0 1 f R L) (hs : Simple R)
    (m : LocalModel R G (point f 1 2) (direction f 1 2)) (hc : InteriorCorrection R G) :
    Early G (point f 1 2) (direction f 1 2) := by
  obtain ⟨A,ht,ha⟩ := hc
  have hj : Correction R G (point f 1 2) (direction f 1 2) (edgeSlope r f) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with ε he he'
    have hp := sub_pos.mpr he'
    have hv : 1-ε < 1 := sub_lt_self _ he
    rw [← h.along_on_ray hs ht hp hv]
    exact ha _ (h.center_star hs hp hv) _
  apply m.second _ h.parallel hj
  · simpa using h.continuity one_pos le_rfl
  · rw [h.coefficient]
    exact (div_pos Triple.sign h.positive).ne'
  rw [h.slope (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  norm_num
end
end PolarHeat.ClassicalType
