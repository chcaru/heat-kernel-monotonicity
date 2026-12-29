/-
A compact family of detectable vectors can be separated by a single finite invariant subspace.
-/
import PolarHeat.StableEigenspaces

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

omit [CompleteSpace H] in
lemma finite_separation {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    {f : Y → H} (hf : Continuous f)
    (hp : ∀ y ∈ s, ∃ V, Stable T V ∧ f y ∉ Vᗮ) :
    ∃ V, Stable T V ∧ ∀ y ∈ s, f y ∉ Vᗮ := by
  apply hs.induction_on (p := fun U => ∃ V, Stable T V ∧ ∀ y ∈ U, f y ∉ Vᗮ)
  · exact ⟨⊥,stable_zero T,by simp⟩
  · rintro S U h ⟨V,hV,hU⟩
    exact ⟨V,hV,fun y hy => hU _ (h hy)⟩
  · rintro S U ⟨V,hV,hS⟩ ⟨W,hW,hU⟩
    refine ⟨V ⊔ W,hV.sup hW,?_⟩
    rintro y (h|h) he
    · exact hS y h (Submodule.orthogonal_le le_sup_left he)
    exact hU y h (Submodule.orthogonal_le le_sup_right he)
  intro y hy
  obtain ⟨V,hV,h⟩ := hp y hy
  have ho := (V.isClosed_orthogonal.isOpen_compl.preimage hf)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h),V,hV,fun _ ht => ht⟩

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

lemma separates [μ.IsOpenPosMeasure] (hb : Continuous b) {v : H}
    (hv : v ≠ 0) (ht : ∀ w : H, (∀ x, ⟪b x,w⟫ = 0) → ⟪v,w⟫ = 0) :
    ∃ V, Stable (moment μ b) V ∧ v ∉ Vᗮ := by
  by_contra! he
  have h0 := stable_null (compact_moment μ hb) (symmetric μ hb) he
  exact hv (inner_self_eq_zero.mp (ht v (kernel hb h0)))

theorem separates_pair (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hb : Continuous b) (hi : Function.Injective b) {x y : X} (hne : x ≠ y) :
    ∃ V, Stable (moment μ b) V ∧ b x - b y ∉ Vᗮ := by
  apply separates hb (sub_ne_zero.mpr (hi.ne hne))
  intro w hw
  rw [inner_sub_left,hw,hw,sub_zero]

end
end PolarHeat.Representation
