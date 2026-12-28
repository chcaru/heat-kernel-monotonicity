/-
Equivariant matching of nearby levels of an affine path with prescribed changes of critical value.
-/
import ClassicalGroups.AffineShift

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace G]

variable {d : E → ℝ} {c : ℝ → ℝ}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace G] in
theorem residual_zero (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d) (hc : ContDiff ℝ ∞ c)
    {x : E} (h : S.diff f x = 0) (h' : S.diff d x = 0) : S.diff (c ∘ f - d) x = 0 := by
  have h1 := S.derivative hf x
  have h2 := S.derivative hd x
  rw [h] at h1
  rw [h'] at h2
  have he := (((hc.differentiable (by simp) _).hasFDerivAt.comp 0 h1).sub h2).fderiv
  simp only [ContinuousLinearMap.comp_zero,sub_zero] at he
  exact he

theorem move_levels (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d) (hc : ContDiff ℝ ∞ c)
    (hi : S.Inv f) (hj : S.Inv d) (hn : S.Clean (S.diff f))
    (hz : ∀ x ∈ S.K, S.diff f x = 0 → c (f x) = d x ∧ S.diff d x = 0) :
    ∃ u : ℝ × E → V, (∀ x, u (0,x) = 0) ∧
      (∀ x ∈ S.K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ u z) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S.K,
        (S.diff f x = 0 → u (t,x) = 0) ∧ (∀ g, u (t,S.a.act g x) = S.b.act g (u (t,x))) ∧
        shift f d t (S.move x (u (t,x))) = f x + t * c (f x)) := by
  have hq := S.smooth_diff hf
  have e (g : G) (x : E) (hx : x ∈ S.K) := S.diff_equiv hf hi g hx
  obtain ⟨B,hB,b,b'⟩ := S.linear_factor hq (S.smooth_diff hd) e
    (fun g _ hx => S.diff_equiv hd hj g hx) hn (fun x hx h => (hz x hx h).2)
  have hr : S.Inv (c ∘ f - d) :=
    fun g x hx => by simp only [Pi.sub_apply,Function.comp_apply,hi g _ hx,hj g _ hx]
  obtain ⟨M,hM,m,m'⟩ := S.quadratic_factor hq ((hc.comp hf).sub hd) e hr hn
    (fun x hx h => ⟨sub_eq_zero.mpr (hz x hx h).1,S.residual_zero hf hd hc h (hz x hx h).2⟩)
  let A : S.Fields := ⟨_,_,_,_,hq,hB,hM,S.taylor_smooth hf hd,e,b',m',S.taylor_equiv hf hd hi hj⟩
  obtain ⟨u,hu,hs,h⟩ := A.solve
  refine ⟨u,hu,hs,?_⟩
  filter_upwards [h] with t ht x hx
  obtain ⟨ha,hb,he⟩ := ht x hx
  refine ⟨ha,hb,?_⟩
  dsimp only [A] at he
  rw [b x hx,m x hx] at he
  rw [S.taylor_eq hf hd,add_assoc,he]
  simp only [Function.comp_apply]
  ring

end Scene
end
end HeatKernel.ClassicalGroups.Matching
