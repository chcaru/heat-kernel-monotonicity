/-
Triality in rank four, acting on both period bases and root lists.
-/
import PolarHeat.PeriodCases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V}

lemma Chart.transform (h : Chart r f) (T : V ≃ₗᵢ[ℝ] V) : Chart r (T ∘ f) := by
  refine ⟨⟨⟨fun i => by simpa using h.hf.pos i, fun i j e => ?_⟩,
    fun i => by simpa using h.size i⟩,?_⟩
  · simp [h.hf.ortho i j e]
  have he (x) (hx : x ∈ space f) : T x ∈ space (T ∘ f) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact space_mem _ i
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a v _ hv => rw [map_smul];exact Submodule.smul_mem _ a hv
  apply top_unique
  intro x _
  obtain ⟨u,rfl⟩ := T.surjective x
  exact he u (by rw [h.spans];trivial)

lemma Chart.quad (h : Chart r b) : Quad r (b 0) (b 1) (b 2) (b 3) :=
  ⟨h.positive,h.size _,h.size _,h.size _,h.size _,h.hf.ortho _ _ (by decide),
    h.hf.ortho _ _ (by decide),h.hf.ortho _ _ (by decide),h.hf.ortho _ _ (by decide),
    h.hf.ortho _ _ (by decide),h.hf.ortho _ _ (by decide)⟩

lemma axes_span_of (h : space b = ⊤) : space (axes (b 0) (b 1) (b 2) (b 3)) = ⊤ := by
  let W := space (axes (b 0) (b 1) (b 2) (b 3))
  have ha : b 0 ∈ W := space_mem _ 0
  have hb : b 1 + b 2 + b 3 ∈ W := space_mem _ 1
  have hc : b 1 + b 2 - (2:ℝ) • b 3 ∈ W := space_mem _ 2
  have hd : b 1 - b 2 ∈ W := space_mem _ 3
  have h₃ : b 3 ∈ W := by
    convert! W.smul_mem (1/3:ℝ) (W.sub_mem hb hc) using 1
    module
  have h₁ : b 1 ∈ W := by
    convert! W.smul_mem (1/2:ℝ) (W.add_mem (W.sub_mem hb h₃) hd) using 1
    module
  have h₂ : b 2 ∈ W := by simpa using W.sub_mem h₁ hd
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ha
  · exact h₁
  · exact h₂
  · exact h₃

lemma Chart.axes_span (h : Chart r b) : space (axes (b 0) (b 1) (b 2) (b 3)) = ⊤ := axes_span_of h.spans
end
end PolarHeat.ClassicalType
