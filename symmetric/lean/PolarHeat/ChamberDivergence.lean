/-
Zero integral of the divergence on the open polytope. The proof uses the full tangent condition at every supporting hyperplane.
-/
import PolarHeat.CutoffFluxBound
import PolarHeat.LipschitzIntegration

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

def room (W : Finset (Mirror V)) : Set V := {x | InteriorPoint (W : Set (Mirror V)) x}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma room_open (W : Finset (Mirror V)) : IsOpen (room W) := by
  simp only [room,InteriorPoint,Finset.mem_coe,Set.setOf_forall]
  exact isOpen_biInter_finset fun w _ => isOpen_lt continuous_const (continuous_const.inner continuous_id)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma room_sub (W : Finset (Mirror V)) : room W ⊆ region (W : Set (Mirror V)) :=
  fun _ h w hw => (h w hw).le

theorem vanishing (hc : IsCompact (region (W : Set (Mirror V)))) (ha : LocallyLipschitz A)
    (hh : Tangent W A) : (∫ x in room W, divergence A x) = 0 := by
  let U := region (W : Set (Mirror V))
  obtain ⟨B,hB,hb⟩ := mask_bound hc ha hh
  let F (m : ℕ) (x : V) := fderiv ℝ (mask W m) x (A x) + mask W m x * divergence A x
  have hf (m : ℕ) : Integrable (F m) ∧ (∫ x, F m x) = 0 :=
    flux_integral ha ((mask_smooth W m).of_le (by simp)) (mask_support hc (by positivity))
  let g := U.indicator (fun x => B + |divergence A x|)
  have hi : Integrable g := (integrable_indicator_iff hc.measurableSet).mpr
    ((integrableOn_const hc.measure_lt_top.ne).add (flux_finite hc ha).abs)
  have hd (m : ℕ) (x : V) : ‖F m x‖ ≤ g x := by
    rw [Real.norm_eq_abs]
    by_cases h : x ∈ U
    · rw [show g x = _ from Set.indicator_of_mem h _]
      refine (abs_add_le ..).trans (add_le_add (hb _ h _) ?_)
      rw [abs_mul,abs_of_nonneg (mask_range W m x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (mask_range W m x).2
    have hn : ¬InteriorPoint (W : Set (Mirror V)) x := fun h' => h (room_sub W h')
    simp [F,mask_out (Nat.cast_nonneg m) hn,mask_zero (Nat.cast_nonneg m) hn,g,h]
  let H := (room W).indicator (divergence A)
  have hl (x : V) : Tendsto (fun m => F m x) atTop (𝓝 (H x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mask_eventually W x] with m hm
    by_cases h : x ∈ {z | InteriorPoint (W : Set (Mirror V)) z}
    · simp only [F,H,room,hm.1,hm.2,Set.indicator_of_mem h,_root_.zero_apply,zero_add,one_mul]
    simp only [F,H,room,hm.1,hm.2,Set.indicator_of_notMem h,_root_.zero_apply,zero_add,zero_mul]
  have ht := tendsto_integral_of_dominated_convergence g
    (fun m => (hf m).1.aestronglyMeasurable) hi (fun m => Eventually.of_forall (hd m))
      (Eventually.of_forall hl)
  rw [← integral_indicator (room_open W).measurableSet]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun m => (hf m).2.symm))

end
end PolarHeat.Chamber
