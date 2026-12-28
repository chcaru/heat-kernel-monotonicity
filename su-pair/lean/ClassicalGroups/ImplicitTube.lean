/-
A uniform implicit equation in the small parameter and its uniqueness near the zero section.
-/
import ClassicalGroups.ThinTube

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


variable {K : Set E} {F : ℝ × E × V → V}

theorem implicit_tube (hk : IsCompact K) (hf : ContDiff ℝ ∞ F) :
    ∃ h : ℝ × E → V, ∀ x ∈ K,
      h (0,x) = 0 ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ h z ∧ h z = z.1 • F (z.1,z.2,h z)) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),x,(0:V)), z.2.2 = z.1 • F z → h (z.1,z.2.1) = z.2.2) := by
  let f := fun z : ℝ × E × V => (z.2.1,z.2.2 - z.1 • F z)
  have hs : ContDiff ℝ ∞ f := contDiff_snd.fst.prodMk (contDiff_snd.snd.sub (contDiff_fst.smul hf))
  have he (y : E × V) : f (0,y) = y := by simp [f]
  obtain ⟨g,hg⟩ := reverse_near (hk.prod (isCompact_singleton (x := (0:V))))
    (fun _ _ => Eventually.of_forall fun _ => hs.contDiffAt) he
  let i := fun z : ℝ × E => (z.1,z.2,(0:V))
  have hi : ContDiff ℝ ∞ i := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  refine ⟨fun z => (g (i z)).2,fun x hx => ?_⟩
  obtain ⟨hl,hr⟩ := hg (x,0) ⟨hx,rfl⟩
  have hc := hl.self_of_nhds
  simp only [he] at hc
  refine ⟨congrArg Prod.snd hc,?_,?_⟩
  · filter_upwards [(hi.continuous.tendsto (0,x)).eventually hr] with z hz
    have h1 := congrArg Prod.fst hz.2
    have h2 := congrArg Prod.snd hz.2
    change (g (i z)).1 = z.2 at h1
    refine ⟨(hz.1.comp z hi.contDiffAt).snd,?_⟩
    change (g (i z)).2 - z.1 • F (z.1,g (i z)) = 0 at h2
    change (g (i z)).2 - z.1 • F (z.1,(g (i z)).1,(g (i z)).2) = 0 at h2
    rw [h1] at h2
    exact sub_eq_zero.mp h2
  · filter_upwards [hl] with z hz hfix
    have hq : f z = (z.2.1,0) := Prod.ext rfl (sub_eq_zero.mpr hfix)
    rw [hq] at hz
    exact congrArg Prod.snd hz
end
end HeatKernel.ClassicalGroups.Matching
