/-
Smooth dependence of pointwise composition on a continuous path in the uniform norm.
-/
import PolarHeat.PathOperator

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]


variable {f : E → F}

def post (hf : Continuous f) (u : C(X,E)) : C(X,F) :=
  ⟨f ∘ u,hf.comp u.continuous⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma post_continuous (hf : Continuous f) : Continuous (post (X := X) hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.eval continuous_snd)

lemma post_deriv (hf : ContDiff ℝ ∞ f) (u : C(X,E)) :
    HasFDerivAt (post hf.continuous)
      (act (post (hf.fderiv_right (m := ∞) (by simp)).continuous u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hd := (hf.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨δ,hδ,hr⟩ := uniformity_basis_dist.mem_iff.mp
    (isCompact_range u.continuous |>.uniformContinuousAt_of_continuousAt _ (fun _ _ =>
      hd.continuousAt) (dist_mem_uniformity hε))
  filter_upwards [ball_mem_nhds u hδ] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (v-u)))).mpr
  intro i
  have hb (x : E) (hx : x ∈ ball (u i) δ) :
      ‖fderiv ℝ f x - fderiv ℝ f (u i)‖ ≤ ε := by
    rw [← dist_eq_norm,dist_comm]
    exact le_of_lt (hr (a := (u i,x)) (by change dist (u i) x < δ; rw [dist_comm]; exact hx) (Set.mem_range_self _))
  have hv' : v i ∈ ball (u i) δ := by
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,dist_eq_norm] at hv
    exact ((v-u).norm_coe_le_norm i).trans_lt hv
  exact ((convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ _ => hf.differentiable (by simp) _) hb (mem_ball_self hδ) hv').trans
    (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm i) hε.le)


theorem post_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (post (X := X) hf.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa using post_continuous hf.continuous (X := X)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (post_deriv hf u).differentiableAt, fun h => by simp at h,?_⟩
    have hd := hf.fderiv_right (m := ∞) (by simp)
    have he : fderiv ℝ (post (X := X) hf.continuous) = act ∘ post hd.continuous :=
      funext fun u => (post_deriv hf u).fderiv
    rw [he]
    exact act.contDiff.comp (ih hd)

end
end PolarHeat.Geometry
