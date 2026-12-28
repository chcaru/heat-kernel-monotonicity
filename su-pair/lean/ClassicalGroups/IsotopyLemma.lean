/-
Equivariant level equivalence on a compact translated atlas. The proof uses exact local steps and connectedness.
-/
import ClassicalGroups.CriticalLevels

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

theorem isotopy {C : Set E} {h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hi : S.Inv f) (hj : S.Inv h) (hl : S.Levels C f h)
    (hC : ∀ s ∈ segment, ∀ x ∈ S.K, S.diff (mix f h s) x = 0 ↔ x ∈ C)
    (hn : ∀ s ∈ segment, S.Clean (S.diff (mix f h s))) :
    S.Equivalent C f h := by
  have hd : ContDiff ℝ ∞ (h-f) := hh.sub hf
  have hk : S.Inv (h-f) := fun g x hx => by simp [hi g _ hx,hj g _ hx]
  have hz (x : E) (hx : x ∈ S.K) (hc : x ∈ C) : S.diff (h-f) x = 0 := by
    have h1 := (hC 1 ⟨zero_le_one,le_rfl⟩ x hx).mpr hc
    have h0 := (hC 0 ⟨le_rfl,zero_le_one⟩ x hx).mpr hc
    rw [mix_one] at h1
    rw [mix_zero] at h0
    have e := ((S.derivative hh x).sub (S.derivative hf x)).fderiv
    rw [h1,h0,sub_zero] at e
    exact e
  have ha (s : ℝ) (hs : s ∈ segment) :
      ∀ᶠ t in 𝓝[segment] s, S.Equivalent C (mix f h s) (mix f h t) := by
    have hs' : ContDiff ℝ ∞ (mix f h s) :=
      (contDiff_const.mul hf).add (contDiff_const.mul hh)
    have hi' : S.Inv (mix f h s) := fun g x hx => by simp [mix,hi g _ hx,hj g _ hx]
    have he := S.nearby_levels hs' hd hi' hk (hn s hs) (hC s hs) hz (hl s hs).1 (hl s hs).2
    have ht : Tendsto (fun t => t-s) (𝓝[segment] s) (𝓝 0) := by
      simpa using! (show ContinuousWithinAt (fun t => t-s) segment s by fun_prop).tendsto
    filter_upwards [ht.eventually he] with t h'
    rwa [mix_shift] at h'
  have e := (isPreconnected_Icc (a := (0:ℝ)) (b := 1)).induction₂
    (fun s t => S.Equivalent C (mix f h s) (mix f h t)) ha
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
    (x := 0) (y := 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  simpa only [mix_zero,mix_one] using e

end Scene
end
end HeatKernel.ClassicalGroups.Matching
