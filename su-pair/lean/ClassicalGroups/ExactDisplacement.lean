/-
Existence of a smooth equivariant displacement solving the scalar equation exactly.
-/
import ClassicalGroups.CorrectionIdentity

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
namespace Fields

variable {S} (D : S.Fields) [FiniteDimensional ℝ V]

theorem solve [FiniteDimensional ℝ E] [CompactSpace G] :
    ∃ u : ℝ × E → V, (∀ x, u (0,x) = 0) ∧
      (∀ x ∈ S.K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ u z) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S.K,
        (D.q x = 0 → u (t,x) = 0) ∧ (∀ g, u (t,S.a.act g x) = S.b.act g (u (t,x))) ∧
        D.q x (u (t,x)) + t * D.B x (D.q x) (u (t,x)) +
          D.R (t,x,u (t,x)) (u (t,x)) (u (t,x)) = t * D.q x (D.M x (D.q x))) := by
  obtain ⟨Y,hY,h⟩ := implicit_symmetric S.compact D.smooth_rhs S.a.cont
    (S.b.dual.hom S.b).cont S.mem D.equivariant
  refine ⟨fun z => D.step z.1 z.2 (Y z),fun x => zero_smul _ _,?_,?_⟩
  · intro x hx
    filter_upwards [hY x hx] with z hz
    exact contDiffAt_fst.smul (((D.sM.contDiffAt.comp z contDiffAt_snd).add hz).clm_apply
      (D.sq.contDiffAt.comp z contDiffAt_snd))
  · filter_upwards [h] with t ht x hx
    obtain ⟨he,ha⟩ := ht x hx
    refine ⟨fun hq => by simp [step,hq],fun g => ?_,D.scalar_eq t x _ he⟩
    dsimp only [step]
    rw [D.eM,ha,← map_add,D.eq g x hx,Rep.hom_apply,map_smul]

end Fields

end Scene
end
end HeatKernel.ClassicalGroups.Matching
