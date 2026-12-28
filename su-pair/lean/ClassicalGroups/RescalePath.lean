/-
Rescaling from a small interval around zero to a full smooth isotopy.
-/
import ClassicalGroups.NearIsotopy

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

def rescale (u : ℝ × E → E) (t : ℝ) (z : ℝ × E) := u (t*z.1,z.2)

omit [IsTopologicalGroup G] in
theorem rescaled {u : ℝ × E → E} {C : Set E} {t : ℝ}
    (h : ∀ x ∈ S.K, u (0,x) = x) (hu : ∀ s ∈ segment, S.Good C u (t*s)) :
    S.Through C (rescale u t) := by
  refine ⟨fun x hx => by rw [rescale,mul_zero,h x hx],fun s hs x hx => ?_⟩
  obtain ⟨hc,ha⟩ := hu s hs x hx
  exact ⟨hc.comp (f := fun z => (t*z.1,z.2)) (s,x)
    ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd),ha⟩

omit [IsTopologicalGroup G] in
theorem rescale_isotopy [FiniteDimensional ℝ E] {u : ℝ × E → E} {C : Set E}
    (h0 : ∀ x, u (0,x) = x) (hu : ∀ x ∈ S.K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ u z)
    (hm : ∀ z, u z ∈ S.K ↔ z.2 ∈ S.K) (he : ∀ᶠ t in 𝓝 (0:ℝ), S.Good C u t) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ v, S.Isotopic C (rescale u t) v := by
  obtain ⟨v,hv,h⟩ := S.reversible h0 hu hm he
  let prop := fun t => S.Good C u t ∧ S.Good C v t ∧
    ∀ x ∈ S.K, v (t,u (t,x)) = x ∧ u (t,v (t,x)) = x
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ segment, prop (t*s) := by
    refine tube (p := fun z : ℝ × ℝ => prop (z.1*z.2)) isCompact_Icc fun s _ => ?_
    have hc : Tendsto (fun z : ℝ × ℝ => z.1*z.2) (𝓝 (0,s)) (𝓝 0) := by
      simpa using! (continuous_fst.mul continuous_snd).tendsto ((0:ℝ),s)
    exact hc.eventually (he.and h)
  filter_upwards [ht] with t ht'
  exact ⟨rescale v t,S.rescaled (fun x _ => h0 x) (fun s hs => (ht' s hs).1),
    S.rescaled hv (fun s hs => (ht' s hs).2.1),fun s hs => (ht' s hs).2.2⟩

end Scene
end
end HeatKernel.ClassicalGroups.Matching
