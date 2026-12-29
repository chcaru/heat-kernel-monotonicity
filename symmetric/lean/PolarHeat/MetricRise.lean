/-
A positive one-sided endpoint derivative witnessed along a fixed minimizing segment on the original space.
-/
import PolarHeat.EventualRise
import PolarHeat.QuotientTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {G : ℝ → V → ℝ} {x v w z ξ : V}
    {X : Type*} [MetricSpace X] {K : ℝ → X → X → ℝ} {M : LocalFlats X L}


structure Rejection (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop where
  finite : (good L G).Finite
  rise : NormalRise L G

def Represents (M : LocalFlats X L) (K : ℝ → X → X → ℝ) (G : ℝ → V → ℝ) : Prop :=
  ∀ t, 0 < t → ∃ c : ℝ, 0 < c ∧ M.Profile (fun x y => c * K t x y) (G t)

lemma Periodic.endpoint {g : V → ℝ} (hp : Periodic L g) (hd : DifferentiableAt ℝ g x)
    (hz : z ∈ L) : HasDerivAt (fun s : ℝ => g (s • (x-z))) (fderiv ℝ g x (x-z)) 1 := by
  have he : HasDerivAt (fun s : ℝ => s • (x-z) + z) (x-z) 1 := by
    simpa using (((hasDerivAt_id' (1:ℝ)).smul_const (x-z)).add_const z)
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) he (by simp)
  have ea (y : V) : g (y+z) = g y := by simpa using (hp (y+z) z hz).symm
  simpa only [Function.comp_def,ea] using hh

variable [Nonempty X]

lemma Represents.inclusion (h : Represents M K G) : timesOf K ⊆ good L G := by
  intro t ht
  obtain ⟨c,hc,hp⟩ := h t ht.1
  exact ⟨ht.1,hp.weak.mp (fun γ hg s hs u hu hsu =>
    mul_le_mul_of_nonneg_left (ht.2 γ hg hs hu hsu) hc.le)⟩

theorem NormalRise.metric (h : NormalRise L G) (hk : RegularKernel L G)
    (he : Represents M K G) : LastingRise K := by
  obtain ⟨x,z,hz,hp⟩ := h
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨f,hf⟩ := M.chart a
  refine ⟨fun s => f (s • (x-z)),M.segment hf hz.translate,?_,?_⟩
  · dsimp only
    rw [zero_smul,one_smul,M.center _ _ hf,(M.cell hf).mp hz.translate,norm_pos_iff]
    obtain ⟨t,ht⟩ := hp.exists
    exact fun h0 => by rw [h0,map_zero] at ht; exact (lt_irrefl _ ht)
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with t ht ht'
  obtain ⟨c,hc,hf'⟩ := he t ht'
  refine ⟨_,div_pos ht hc,?_⟩
  have hd := ((hk.periodic t ht').endpoint ((hk.smooth _ ht').differentiable one_ne_zero x)
    hz.1).div_const c
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [zero_smul,M.center _ _ hf,← hf' a f hf, mul_div_cancel_left₀ _ hc.ne']

theorem Rejection.metric (h : Rejection L G) (hk : RegularKernel L G)
    (he : Represents M K G) : Failure K :=
  ⟨h.finite.subset he.inclusion,h.rise.metric hk he⟩
end
end PolarHeat
