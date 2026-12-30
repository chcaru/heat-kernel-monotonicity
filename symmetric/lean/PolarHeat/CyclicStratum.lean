/-
Perpendicular edge and short-time exclusion for the coroot lattice in type A.
-/
import PolarHeat.EdgeStratum
import PolarHeat.StratumEarly
import PolarHeat.ARootSpan

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.TypeA
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Stratum Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

variable {n : ℕ} {u : Fin n → V} {i j : Fin n} {r m : ℝ}

lemma Frame.perpendicular (h : Frame r u) (hi : i ≠ j) :
    ⟪point u i j,direction u j⟫ = 0 := by
  have hp : 0 < (n:ℝ) - 1 := by linarith [h.rank_real]
  have hn : 0 < (n:ℝ) := by linarith
  rw [direction,real_inner_smul_right,point,inner_sub_left,inner_neg_left,real_inner_smul_left,
    h.value,h.value,h.gram,h.gram,if_neg hi,if_pos rfl]
  field_simp
  ring

lemma Frame.two_sided (h : Frame r u) (hi : i ≠ j) :
    Exceptional.Edge (coroots u) (point u i j) (direction u j) := by
  have hr : 0 < (n:ℝ)-1 := by linarith [h.rank_real]
  have ha : 0 < 1/((n:ℝ)-1) := by positivity
  have hb : 1/((n:ℝ)-1) < 1 := (div_lt_one hr).mpr (by linarith [h.rank_real])
  have hc : Tendsto (fun s : ℝ => 1/((n:ℝ)-1)+s*n) (𝓝 0) (𝓝 (1/((n:ℝ)-1))) := by
    simpa using! ((continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun s : ℝ => 1/((n:ℝ)-1)+s*n)).tendsto 0)
  filter_upwards [hc.eventually (Icc_mem_nhds ha hb)] with s hs
  rw [show point u i j + s • direction u j = -u i-(1/((n:ℝ)-1)+s*n) • u j by
    unfold point direction; module]
  exact h.line_cell hi hs

set_option maxHeartbeats 450000 in
lemma Family.line (h : Family r m u R) (hc : CentralForm R (corootSpan R))
    (hi : i ≠ j) : Line R (point u i j) (direction u j) := by
  refine of_edge hc (by rw [h.lattice hc.toSimple];exact h.toFrame.two_sided hi) ?_
  rw [h.check hc.toSimple (zero_test _ _)]
  intro k l
  have hr : 0 < (n:ℝ)-1 := by linarith [h.toFrame.rank_real]
  have ha : 0 < 1/((n:ℝ)-1) := by positivity
  have hb : 1/((n:ℝ)-1) < 1 := (div_lt_one hr).mpr (by linarith [h.toFrame.rank_real])
  simp only [preservesZero,point,direction,inner_sub_right,
    inner_neg_right,real_inner_smul_right,h.toFrame.root_value]
  split_ifs <;> grind

theorem Family.finite_of_formula [FiniteDimensional ℝ V] [DiscreteTopology (corootSpan R)]
    (h : Family r m u R) (a : StarFlow R G) (hk : RegularKernel (corootSpan R) G)
    (p : ∀ q d, Line R q d → Formula R G q d) : (good (corootSpan R) G).Finite := by
  have hn := h.rank
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hi : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have he := h.line a.central hi
  have hh := h.toFrame.foot hi
  rw [← h.lattice a.central.toSimple] at hh
  exact hh.finite hk ((p _ _ he).early a he (h.toFrame.perpendicular hi)
    (.inl ((h.model a.central).foot_sign hi).ne))
end
end PolarHeat.TypeA
