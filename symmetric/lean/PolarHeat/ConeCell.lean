/-
The open side of every incident period wall lies in the nearest coroot cell locally.
-/
import PolarHeat.ConeDerivative
import PolarHeat.CutoffBounds
import PolarHeat.StarCell

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

lemma mult_pos (h : StarFlow R G) (i : ι) : 0 < mult (R i) := by
  have hp := h.central.positive i
  rw [← mult_eq h] at hp
  exact_mod_cast hp

lemma cone_side (h : StarFlow R G) (hx : W R q x ≠ 0) {i : ι} (hi : i ∈ incident R q) :
    0 < side q (R i).a x := by
  refine (side_nonneg ..).lt_of_ne ?_
  intro he
  apply hx
  exact prod_eq_zero hi (by rw [← he,zero_pow (mult_pos h i).ne'])

lemma cone_cell (h : StarFlow R G) (e : Line R q d) :
    ∀ᶠ x in 𝓝 (0:V), W R q x ≠ 0 → InCell (corootSpan R) (q+x) := by
  have hs (i : ι) : ∀ᶠ x in 𝓝 (0:V), W R q x ≠ 0 → |⟪(R i).a,q+x⟫| < 1 := by
    rcases (e.bounds i).eq_or_lt with hi|hi
    · have hc : Continuous (fun x : V => |⟪(R i).a,x⟫|) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show |⟪(R i).a,(0:V)⟫| < 1 by simp))] with x hx hw
      have hp := cone_side h hw (mem_inc.mpr (inc_wall hi))
      rw [inner_add_right,abs_lt]
      rw [abs_lt] at hx
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with hq|hq <;>
        simp [side,hq] at hp ⊢ <;> constructor <;> linarith
    have hc : Continuous (fun x : V => |⟪(R i).a,q+x⟫|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show |⟪(R i).a,q+(0:V)⟫| < 1 by simpa))] with x hx _
    exact hx
  filter_upwards [eventually_all.mpr hs] with x hx hw
  exact (h.central.interior h.weyl (x := q+x) (fun i => hx i hw)).1

open Metric
lemma radial_cut {P : V → Prop} (hp : ∀ᶠ x in 𝓝 (0:V), P x) :
    ∃ χ : V → ℝ, Truncation χ ∧ (∀ A : V ≃ₗᵢ[ℝ] V, ∀ x, χ (A x) = χ x) ∧
       ∀ x ∈ tsupport χ, P x := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  let b : ContDiffBump (0:ℝ) := ⟨δ^2/2,δ^2,by positivity,half_lt_self (by positivity)⟩
  let χ := fun x : V => b (‖x‖^2)
  have hk : Function.support χ ⊆ closedBall (0:V) δ := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! he
    apply hx
    apply b.zero_of_le_dist
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_lt_sq₀ hδ.le (norm_nonneg _)).mpr he |>.le
  have ht : Tendsto (fun x : V => ‖x‖^2) (𝓝 0) (𝓝 0) := by
    simpa using! (contDiff_norm_sq ℝ (E := V) (n := 1)).continuous.tendsto 0
  exact ⟨χ,⟨b.contDiff.comp (contDiff_norm_sq ℝ),fun _ => b.nonneg,fun _ => b.le_one,
    ht.eventually b.eventuallyEq_one,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hk⟩,
    fun A x => by simp [χ],fun _ hx => hs (closure_minimal hk isClosed_closedBall hx)⟩
end
end PolarHeat.Stratum
