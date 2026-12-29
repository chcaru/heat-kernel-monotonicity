/-
Equal Gram kernels induce a unique unitary action on the span of the evaluation vectors.
-/
import PolarHeat.UnitaryOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {X : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def graphSpan (a b : X → E) := Submodule.span ℂ (Set.range fun x => (a x,b x))

variable {a b : X → E} {p q : E × E}

lemma graph_inner (h : ∀ x y, inner ℂ (b x) (b y) = inner ℂ (a x) (a y))
    (hp : p ∈ graphSpan a b) (hq : q ∈ graphSpan a b) :
    inner ℂ p.2 q.2 = inner ℂ p.1 q.1 := by
  induction hp,hq using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact h x y
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ e f => simp [inner_add_left,e,f]
  | add_right _ _ _ _ _ _ e f => simp [inner_add_right,e,f]
  | smul_left _ _ _ _ _ e => simp [inner_smul_left,e]
  | smul_right _ _ _ _ _ e => simp [inner_smul_right,e]

lemma graph_norm (h : ∀ x y, inner ℂ (b x) (b y) = inner ℂ (a x) (a y))
    (hp : p ∈ graphSpan a b) : ‖p.2‖ = ‖p.1‖ := by
  have he := graph_inner h hp hp
  simp only [inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast he

lemma graph_exists (a b : X → E) (hs : Submodule.span ℂ (Set.range a) = ⊤) (u : E) :
    ∃ v, (u,v) ∈ graphSpan a b := by
  have hu : u ∈ Submodule.span ℂ (Set.range a) := by simp [hs]
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    exact ⟨b x,Submodule.subset_span ⟨x,rfl⟩⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add u v _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,Submodule.add_mem _ hx hy⟩
  | smul k u _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨k • x,Submodule.smul_mem _ k hx⟩

lemma gram_action [FiniteDimensional ℂ E]
    (hs : Submodule.span ℂ (Set.range a) = ⊤)
    (h : ∀ x y, inner ℂ (b x) (b y) = inner ℂ (a x) (a y)) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, U (a x) = b x := by
  choose U hu using graph_exists a b hs
  have he (u v : E) (hv : (u,v) ∈ graphSpan a b) : U u = v := by
    have hn := graph_norm h (Submodule.sub_mem _ (hu u) hv)
    simpa [sub_eq_zero] using hn
  let F : E →ₗᵢ[ℂ] E := {
    toFun := U
    map_add' := fun u v => he _ _ (Submodule.add_mem _ (hu u) (hu v))
    map_smul' := fun c u => he _ _ (Submodule.smul_mem _ c (hu u))
    norm_map' := fun u => graph_norm h (hu u) }
  exact ⟨F.toLinearIsometryEquiv rfl,fun x => he _ _ (Submodule.subset_span ⟨x,rfl⟩)⟩
end
end PolarHeat
