/-
Smooth division by the differential at a critical point with straight critical sheet.
-/
import ClassicalGroups.GroupPatch

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace Atlas

variable (D : Atlas E V) {q : E → V →L[ℝ] ℝ} {f : E → W}

def Clean (D : Atlas E V) (q : E → V →L[ℝ] ℝ) :=
  ∀ x ∈ D.K, q x = 0 → ∀ᶠ y in 𝓝 (0:V), D.diff q x y = 0 → q (D.move x y) = 0

def Factor (D : Atlas E V) (q : E → V →L[ℝ] ℝ) (f : E → W)
    (x : E) (L : (V →L[ℝ] ℝ) →L[ℝ] W) :=
  L (q x) = f x ∧ (q x = 0 → D.diff f x = 0 → L = 0)

omit [FiniteDimensional ℝ E] in
theorem critical_division (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x ∈ D.K, q x = 0 → f x = 0) (hn : D.Clean q)
    {x : E} (hx : x ∈ D.K) (hc : q x = 0) :
    ∃ L : E → (V →L[ℝ] ℝ) →L[ℝ] W, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ L y ∧ (y ∈ D.K → D.Factor q f y (L y)) := by
  obtain ⟨R,A,hA⟩ := recover_normal (hq.comp (D.smooth_move x)) (hn x hx hc)
  let g := f ∘ D.move x
  let C := fun y => chord g (R y) (y - R y)
  have hg : ContDiff ℝ ∞ g := hf.comp (D.smooth_move x)
  have hC : ContDiff ℝ ∞ C := chord_smooth (g := fun _ => g) (hg.comp contDiff_snd)
    R.contDiff (contDiff_id.sub R.contDiff)
  obtain ⟨u,hu,he⟩ := D.chart x hx
  have ht := he.self_of_nhds.1.continuousAt.tendsto
  rw [hu] at ht
  refine ⟨fun y => (C (u y)).comp (A (u y)),?_⟩
  filter_upwards [ht.eventually hA,he] with y h1 h2
  refine ⟨(hC.contDiffAt.comp y h2.1).clm_comp (h1.1.comp y h2.1),fun hy => ?_⟩
  have e := h2.2 hy
  have ha : A (u y) (q y) = u y - R (u y) := by
    simpa only [Function.comp_apply,e] using h1.2.2
  refine ⟨?_,fun hq' hd => ?_⟩
  · have hzero : f (D.move x (R (u y))) = 0 := hz _ ((D.stay _ _).mpr hx) h1.2.1
    unfold C
    rw [ContinuousLinearMap.comp_apply,ha,chord_eval hg,add_sub_cancel]
    simp only [g,Function.comp_apply,hzero,e,sub_zero]
  · rw [hq',map_zero] at ha
    have hr := (sub_eq_zero.mp ha.symm).symm
    have hder : fderiv ℝ g (u y) = 0 := D.along hf hx (by rw [e]; exact hd)
    unfold C
    rw [hr,sub_self,chord_zero,hder]
    simp

end Atlas
end
end HeatKernel.ClassicalGroups.Matching
