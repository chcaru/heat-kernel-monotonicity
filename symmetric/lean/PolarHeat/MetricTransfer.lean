/-
Both directions of the minimizing-cell correspondence, from
local flat charts and their overlap law. All geodesic assertions
use distances in the ambient metric space.
-/
import PolarHeat.ExtendSegment
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

namespace LocalFlats

variable (M : LocalFlats X L) {γ : ℝ → X} {x : V} {K : X → X → ℝ} {k : V → ℝ}

theorem nearest (hf : f ∈ M.charts a) (x : V) :
    ∃ z, Nearest L x z ∧ dist a (f x) = ‖x-z‖ := by
  obtain ⟨g,hg,h0,h1⟩ := M.joining a (f x)
  obtain ⟨j,hj,v,hv,he⟩ := M.straight hg
  rw [h0] at hj
  have he' := he 1 (by simp)
  rw [one_smul,h1] at he'
  obtain ⟨z,hz,heq⟩ := M.overlap _ _ hf _ hj _ _ he'
  rw [h0,h1] at hv
  refine ⟨z,⟨hz,fun w hw => ?_⟩,(heq.trans hv).symm⟩
  have hl := M.short hf 0 (x-w)
  rwa [M.center _ _ hf,M.period _ _ hf x w hw,zero_sub,norm_neg,← hv,← heq] at hl

theorem distance (hf : f ∈ M.charts a) (x : V) : dist a (f x) = ‖proj L x‖ := by
  obtain ⟨z,hz,he⟩ := M.nearest hf x
  have hp : proj L x = proj L (x-z) := proj_eq.mpr (by simpa using L.neg_mem hz.1)
  rw [hp,cell_dist.mp hz.translate,he]

theorem cell (hf : f ∈ M.charts a) : InCell L x ↔ dist a (f x) = ‖x‖ := by
  rw [M.distance hf,cell_dist]

theorem segment (hf : f ∈ M.charts a) (hx : InCell L x) :
    Segment (fun t : ℝ => f (t • x)) := M.realizes hf ((M.cell hf).mp hx)

theorem lift_segment (hg : Segment γ) :
    ∃ f ∈ M.charts (γ 0), ∃ v, InCell L v ∧
      ‖v‖ = dist (γ 0) (γ 1) ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = f (t • v) := by
  obtain ⟨f,hf,v,hv,he⟩ := M.straight hg
  have he' := he 1 (by simp)
  rw [one_smul] at he'
  exact ⟨f,hf,v,(M.cell hf).mpr (by rw [← he',hv]),hv,he⟩

def Profile (K : X → X → ℝ) (k : V → ℝ) : Prop :=
  ∀ a, ∀ f ∈ M.charts a, ∀ x, K a (f x) = k x

omit [InnerProductSpace ℝ V] in
lemma chart (a : X) : ∃ f, f ∈ M.charts a := by
  obtain ⟨f,hf,-⟩ := M.around a a (by simpa using M.positive)
  exact ⟨f,hf⟩

variable [Nonempty X] {M : LocalFlats X L}

omit [InnerProductSpace ℝ V] in
lemma Profile.periodic (h : M.Profile K k) : Periodic L k := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨f,hf⟩ := M.chart a
  intro x z hz
  rw [← h a f hf, M.period _ _ hf _ _ hz, h a f hf]

theorem Profile.weak (h : M.Profile K k) : Decreases K ↔ Radial L k := by
  constructor
  · intro hm x hx
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨f,hf⟩ := M.chart a
    simpa only [zero_smul,M.center _ _ hf,h a f hf] using hm _ (M.segment hf hx)
  intro hm γ hg a ha b hb hab
  obtain ⟨f,hf,x,hx,-,he⟩ := M.lift_segment hg
  dsimp only
  rw [he a ha, he b hb,h _ _ hf,h _ _ hf]
  exact hm x hx ha hb hab

theorem Profile.strict (h : M.Profile K k) : StrictlyDecreases K ↔ StrictRadial L k := by
  constructor
  · intro hm x hx hn
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨f,hf⟩ := M.chart a
    have he : 0 < dist (f ((0:ℝ) • x)) (f ((1:ℝ) • x)) := by
      rw [zero_smul,one_smul,M.center _ _ hf,(M.cell hf).mp hx]
      exact norm_pos_iff.mpr hn
    simpa only [zero_smul,M.center _ _ hf,h a f hf] using hm _ (M.segment hf hx) he
  intro hm γ hg hn a ha b hb hab
  obtain ⟨f,hf,x,hx,hlen,he⟩ := M.lift_segment hg
  dsimp only
  rw [he a ha, he b hb,h _ _ hf,h _ _ hf]
  exact hm x hx (norm_pos_iff.mp (hlen.symm ▸ hn)) ha hb hab

end LocalFlats
end
end PolarHeat
