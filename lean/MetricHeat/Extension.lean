/-
Local regularity in exponential coordinates is equivalent to the
existence of a global ambient extension. A partition of unity glues
the local extensions, preserving the prescribed values on the group.
-/
import MetricHeat.Chart
import MatrixHeat.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

def Axes.Regular (h : Axes B) (f : SU n → ℝ) : Prop :=
  ∀ g, ContDiffAt ℝ 2 (fun x => f (h.patch g x)) 0

theorem Axes.regular_of_extension (h : Axes B) {f : SU n → ℝ}
    {G : Mat n → ℂ} (hg : ContDiff ℝ 2 G) (hv : ∀ g : SU n, G g.val = (f g : ℂ)) :
    h.Regular f := by
  intro g
  have hs := Complex.reCLM.contDiff.comp (hg.comp ((h.patch_smooth g).of_le
    two_le_smooth))
  simpa only [Function.comp_def,hv,Complex.reCLM_apply,Complex.ofReal_re] using
    (hs.contDiffAt (x := 0))

theorem Axes.Regular.local_extension {h : Axes B} {f : SU n → ℝ}
    (hf : h.Regular f) (g : SU n) :
    ∃ G : Mat n → ℝ, ContDiffAt ℝ 2 G g.val ∧ ∀ᶠ y in 𝓝 g, G y.val = f y := by
  refine ⟨fun M => f (h.patch g (localCoord B g M)),?_,?_⟩
  · have hd : ContDiffAt ℝ 2 (fun x => f (h.patch g x)) (localCoord B g g.val) := by
      rw [localCoord_center]
      exact hf g
    exact hd.comp _ ((localCoord_smooth B g).of_le two_le_smooth)
  filter_upwards [h.write_coord g] with y hy
  rw [hy]

theorem glue_extension {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hs : IsClosed S)
    {f : S → ℝ} (h : ∀ x : S, ∃ g : V → ℝ, ContDiffAt ℝ 2 g x.val ∧
      ∀ᶠ y in 𝓝 x, g y.val = f y) :
    ∃ G : V → ℝ, ContDiff ℝ 2 G ∧ ∀ x : S, G x.val = f x := by
  classical
  let T : V → Set ℝ := fun x => if hx : x ∈ S then {f ⟨x,hx⟩} else Set.univ
  have ht : ∀ x, Convex ℝ (T x) := by
    intro x
    unfold T
    split
    · exact convex_singleton _
    exact convex_univ
  have hl : ∀ x : V, ∃ U ∈ 𝓝 x, ∃ g : V → ℝ,
      ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ) 2 g U ∧ ∀ y ∈ U, g y ∈ T y := by
    intro x
    by_cases hx : x ∈ S
    · let a : S := ⟨x,hx⟩
      obtain ⟨g,hd,hg⟩ := h a
      have hh : ∀ᶠ y : V in 𝓝 x, g y ∈ T y := by
        rw [show 𝓝 a = comap Subtype.val (𝓝 x) from nhds_subtype_eq_comap] at hg
        filter_upwards [eventually_comap.mp hg] with y hy
        by_cases h' : y ∈ S
        · simpa only [T,dif_pos h',Set.mem_singleton_iff] using hy ⟨y,h'⟩ rfl
        simp [T,h']
      have hu : ∀ᶠ y : V in 𝓝 x, ContDiffAt ℝ 2 g y := hd.eventually (by simp)
      exact ⟨_,hu.and hh,g,contMDiffOn_iff_contDiffOn.mpr
        (fun y hy => hy.1.contDiffWithinAt),fun y hy => hy.2⟩
    exact ⟨Sᶜ,hs.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun y hy => by simp [T,show y ∉ S from hy]⟩
  obtain ⟨G,hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,V) (n := 2) ht hl
  refine ⟨G,contMDiff_iff_contDiff.mp G.contMDiff,fun x => ?_⟩
  simpa only [T,dif_pos x.property,Set.mem_singleton_iff] using hG x.val

theorem Axes.regular_iff (h : Axes B) (hn : 0 < n) (f : SU n → ℝ) :
    h.Regular f ↔ ∃ G : Mat n → ℂ, ContDiff ℝ 2 G ∧ ∀ x : SU n, G x.val = (f x : ℂ) := by
  refine ⟨fun hf => ?_,fun ⟨G,hg,hv⟩ => h.regular_of_extension hg hv⟩
  have hc : IsCompact (specialUnitaryGroup (Fin n) ℂ : Set (Mat n)) :=
    isCompact_iff_compactSpace.mpr (MatrixHeat.su_compact hn)
  obtain ⟨G,hg,hv⟩ := glue_extension hc.isClosed (f := f) hf.local_extension
  exact ⟨_,Complex.ofRealCLM.contDiff.comp hg,fun x => congrArg Complex.ofReal (hv x)⟩

end
end HeatKernel.FirstFoot.MetricHeat
