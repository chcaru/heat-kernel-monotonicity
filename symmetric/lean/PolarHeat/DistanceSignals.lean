/-
A smooth truncated squared-distance profile with a unique maximum at its center.
-/
import PolarHeat.TestDistances
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Signal

open Metric

variable [CompactSpace X]

def cutoff (χ : ContDiffBump (0:ℝ)) (s : ℝ) := (1-s) * χ s

lemma near (χ : ContDiffBump (0:ℝ)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ χ.rIn) :
    cutoff χ s = 1-s := by
  rw [cutoff,χ.one_of_mem_closedBall,mul_one]
  simpa only [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hs] using h

lemma below (χ : ContDiffBump (0:ℝ)) {s : ℝ} (hs : 0 < s) : cutoff χ s < 1 := by
  unfold cutoff
  by_cases h : s ≤ 1
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr h) χ.le_one).trans_lt (by linarith)
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) χ.nonneg).trans_lt one_pos

lemma regular (χ : ContDiffBump (0:ℝ)) : ContDiff ℝ ∞ (cutoff χ) :=
  (contDiff_const.sub contDiff_id).mul χ.contDiff

def fields (χ : ContDiffBump (0:ℝ)) (x : X) : C(X,ℝ) :=
  ⟨fun y => cutoff χ (dist x y ^ 2 / 2),
    (regular χ).continuous.comp (((continuous_const.dist continuous_id).pow 2).div_const 2)⟩

omit [CompactSpace X] in
lemma injective (χ : ContDiffBump (0:ℝ)) : Function.Injective (fields (X := X) χ) := by
  intro x y h
  by_contra he
  have ht := DFunLike.congr_fun h y
  change cutoff χ (dist x y ^ 2 / 2) = cutoff χ (dist y y ^ 2 / 2) at ht
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,near χ le_rfl χ.rIn_pos.le,sub_zero] at ht
  exact (below χ (half_pos (sq_pos_of_pos (dist_pos.mpr he)))).ne ht

theorem small : ∃ χ : ContDiffBump (0:ℝ),
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (fun p : X × X => fields χ p.1 p.2) := by
  choose B C ho hx hp hy hd using fun x : X => mem_nhds_prod_iff'.mp (action_near (E := E) x)
  have hv x := (ho x).inter (hp x)
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hv
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x,hy x⟩)
  let χ : ContDiffBump (0:ℝ) := ⟨r^2/8,r^2/4,by positivity,by nlinarith⟩
  refine ⟨χ,fun p => ?_⟩
  by_cases he : dist p.1 p.2 < r
  · obtain ⟨x,hx⟩ := h p.1 trivial
    have ha := hx (mem_ball_self hr)
    have hb := hx (mem_ball.mpr ((dist_comm _ _).trans_lt he))
    exact (contMDiffAt_iff_contDiffAt.mpr (regular χ).contDiffAt).comp p
      (hd x (a := p) ⟨ha.1,hb.2⟩)
  have hs : χ.rOut < actionCost p := by
    change r^2/4 < dist p.1 p.2 ^ 2 / 2
    nlinarith [dist_nonneg (x := p.1) (y := p.2)]
  have hc : Continuous (actionCost (X := X)) :=
    ((continuous_fst.dist continuous_snd).pow 2).div_const 2
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds hs)] with q hq
  change cutoff χ (actionCost q) = 0
  rw [cutoff,χ.zero_of_le_dist,mul_zero]
  rw [Real.dist_eq,sub_zero]
  exact hq.le.trans (le_abs_self _)

end Signal

end
end PolarHeat.Riemann
