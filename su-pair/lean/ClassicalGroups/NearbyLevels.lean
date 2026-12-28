/-
A smooth level equivalence for short moves along an affine path with a fixed Morse–Bott locus.
-/
import ClassicalGroups.RescalePath
import ClassicalGroups.RealLevels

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

variable {d : E → ℝ} {C : Set E}

theorem nearby_levels (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d)
    (hi : S.Inv f) (hj : S.Inv d) (hn : S.Clean (S.diff f))
    (hC : ∀ x ∈ S.K, S.diff f x = 0 ↔ x ∈ C)
    (hz : ∀ x ∈ S.K, x ∈ C → S.diff d x = 0)
    (ht : (f '' (S.K ∩ C)).Finite)
    (he : ∀ x ∈ S.K ∩ C, ∀ y ∈ S.K ∩ C, f x = f y → d x = d y) :
    ∀ᶠ t in 𝓝 (0:ℝ), S.Equivalent C f (shift f d t) := by
  obtain ⟨c,hc,hk,h⟩ := level_speed ht he
  obtain ⟨u,h0,hu,hs⟩ := S.move_levels hf hd hc hi hj hn
    fun x hx h' => ⟨h x ⟨hx,(hC x hx).mp h'⟩,hz x hx ((hC x hx).mp h')⟩
  let U := fun z : ℝ × E => S.move z.2 (u z)
  have hu0 (x : E) : U (0,x) = x := by simp [U,h0,S.zero]
  have hU (x : E) (hx : x ∈ S.K) : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ U z := by
    filter_upwards [hu x hx] with z hz
    exact S.smooth.contDiffAt.comp z (contDiffAt_snd.prodMk hz)
  have hG : ∀ᶠ t in 𝓝 (0:ℝ), S.Good C U t := by
    filter_upwards [hs,tube (p := fun z => ContDiffAt ℝ ∞ U z) S.compact hU] with t hs' h' x hx
    obtain ⟨ha,hb,_⟩ := hs' x hx
    refine ⟨h' x hx,(S.stay x _).mpr hx,fun hc' => ?_,fun g => ?_⟩
    · unfold U
      rw [ha ((hC x hx).mpr hc'),S.zero]
    · unfold U
      rw [hb,S.equiv _ _ _ hx]
  have hR := S.rescale_isotopy hu0 hU (fun z => S.stay _ _) hG
  filter_upwards [hR,hs,real_levels hc hk] with t hR' hs' hp
  obtain ⟨p,hp,hp',hp''⟩ := hp
  obtain ⟨v,hv⟩ := hR'
  refine ⟨_,_,_,hv,hp,hp',fun x hx => ?_⟩
  rw [rescale,mul_one,hp'']
  exact (hs' _ hx).2.2

end Scene
end
end HeatKernel.ClassicalGroups.Matching
