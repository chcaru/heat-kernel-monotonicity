/-
Any direction on which the one-sided product is nonzero enters the open minimizing region.
-/
import PolarHeat.InwardWeight

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

lemma inward_star (h : StarFlow R G) (e : Line R q d) (hx : W R q x ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ClassicalType.Star R (q+s • x) := by
  unfold ClassicalType.Star
  rw [eventually_all]
  intro i
  have ht : Tendsto (fun s : ℝ => ⟪(R i).a,s • x⟫) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (show Continuous (fun s : ℝ => ⟪(R i).a,s • x⟫)
      by fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  rcases (e.bounds i).eq_or_lt with hi|hi
  · have hp := cone_side h hx (mem_inc.mpr (inc_wall hi))
    filter_upwards [ht.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) one_pos),
      self_mem_nhdsWithin] with s h₀ hs
    change 0 < s at hs
    simp only [real_inner_smul_right] at h₀
    rw [inner_add_right,abs_lt,real_inner_smul_right]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with hq|hq <;>
      simp [side,hq] at hp ⊢ <;> constructor <;> nlinarith
  have hm := (ht.const_add ⟪(R i).a,q⟫).abs
  rw [add_zero] at hm
  simpa only [inner_add_right] using! hm.eventually (gt_mem_nhds hi)

end
end PolarHeat.Stratum
