/-
Indecomposable positive shortest periods generate and have pairwise nonpositive angles.
-/
import PolarHeat.FirstSplit
import Mathlib.Analysis.InnerProductSpace.Calculus

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


def positives (L : Submodule ℤ V) (r : ℝ) (q : V) :=
  {v | v ∈ Roots L r ∧ 0 < ⟪v,q⟫}

def simple (L : Submodule ℤ V) (r : ℝ) (q : V) :=
  {v | v ∈ positives L r q ∧ ∀ x ∈ positives L r q, ∀ y ∈ positives L r q, v ≠ x+y}

lemma separating (hs : S.Finite) (hn : ∀ v ∈ S, v ≠ 0) :
    ∃ q, ∀ v ∈ S, ⟪v,q⟫ ≠ 0 := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v S hv hs ih =>
    obtain ⟨q,hq⟩ := ih (fun x hx => hn x (Set.mem_insert_of_mem _ hx))
    by_cases he : ⟪v,q⟫ = 0
    · have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, ⟪x,q+t • v⟫ ≠ 0 := by
        apply (eventually_all_finite hs).mpr
        intro x hx
        have hc : Continuous (fun t : ℝ => ⟪x,q+t • v⟫) := by fun_prop
        exact ((hc.continuousWithinAt : ContinuousWithinAt _ (Set.Ioi (0:ℝ)) 0).eventually
          (isOpen_ne.eventually_mem (show ⟪x,q+(0:ℝ) • v⟫ ≠ 0 by simpa using hq _ hx)))
      obtain ⟨t,ht,hu⟩ := (hh.and self_mem_nhdsWithin).exists
      refine ⟨q+t • v,?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · rw [inner_add_right,real_inner_smul_right,he,zero_add]
        exact mul_ne_zero (ne_of_gt hu) (inner_self_ne_zero.mpr (hn _ (Set.mem_insert ..)))
      exact ht _ hx
    refine ⟨q,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact he
    exact hq _ hx

lemma generation [FiniteDimensional ℝ V] [DiscreteTopology L] (m : Minimum L r)
    (hq : ∀ v ∈ Roots L r, ⟪v,q⟫ ≠ 0) :
    Submodule.span ℤ (simple L r q) = Submodule.span ℤ (Roots L r) := by
  let A := Submodule.span ℤ (simple L r q)
  have hp (x) (hx : x ∈ positives L r q) : x ∈ A := by
    by_contra hn
    let U := {v | v ∈ positives L r q ∧ v ∉ A}
    have hu : U.Finite := m.finite.subset fun _ h => h.1.1
    obtain ⟨v,hv,hm⟩ := hu.isCompact.exists_isMinOn ⟨x,hx,hn⟩
      (f := fun v => ⟪v,q⟫) (by fun_prop)
    apply hv.2
    apply Submodule.subset_span
    refine ⟨hv.1,?_⟩
    rintro a ha b hb rfl
    have h₁ : a ∈ A := by
      by_contra hn
      have h : ⟪a+b,q⟫ ≤ ⟪a,q⟫ := hm (show a ∈ U from ⟨ha,hn⟩)
      rw [inner_add_left] at h;linarith [hb.2]
    have h₂ : b ∈ A := by
      by_contra hn
      have h : ⟪a+b,q⟫ ≤ ⟪b,q⟫ := hm (show b ∈ U from ⟨hb,hn⟩)
      rw [inner_add_left] at h;linarith [ha.2]
    exact hv.2 (A.add_mem h₁ h₂)
  refine le_antisymm (Submodule.span_mono fun _ h => h.1.1) (Submodule.span_le.mpr ?_)
  intro v hv
  rcases (hq _ hv).lt_or_gt with h|h
  · simpa using A.neg_mem (hp _ ⟨roots_neg hv,by rw [inner_neg_left];linarith⟩)
  exact hp _ ⟨hv,h⟩

structure Base (S : Set V) (L : Submodule ℤ V) (r : ℝ) (q : V) : Prop where
  minimum : Minimum L r
  roots : S ⊆ Roots L r
  positive : ∀ v ∈ S,0 < ⟪v,q⟫
  obtuse : ∀ v ∈ S,∀ w ∈ S,v ≠ w → ⟪v,w⟫ = -r ∨ ⟪v,w⟫ = 0

lemma base (m : Minimum L r) (h : TriangleLaw L) (hq : ∀ v ∈ Roots L r, ⟪v,q⟫ ≠ 0) :
    Base (simple L r q) L r q := by
  refine ⟨m,fun _ hv => hv.1.1,fun _ hv => hv.1.2,?_⟩
  intro v hv w hw hn
  rcases m.inner_cases h hv.1.1 hw.1.1 with he|he|he|he
  · exact (hn he).elim
  · have ht := hv.1.2
    rw [he,inner_neg_left] at ht
    linarith [hw.1.2]
  · have hu := roots_diff hv.1.1 hw.1.1 he
    rcases (hq _ hu).lt_or_gt with hj|hj
    · have hc : w-v ∈ positives L r q :=
        ⟨by rw [← neg_sub v];exact roots_neg hu,
          by rw [← neg_sub v,inner_neg_left];linarith⟩
      exact (hw.2 _ hc _ hv.1 (sub_add_cancel ..).symm).elim
    exact (hv.2 _ ⟨hu,hj⟩ _ hw.1 (sub_add_cancel ..).symm).elim
  exact he

lemma base_exists [FiniteDimensional ℝ V] [DiscreteTopology L] (m : Minimum L r)
    (h : TriangleLaw L) : ∃ S q, Base S L r q ∧ S.Nonempty ∧ S.Finite ∧
      Submodule.span ℤ S = Submodule.span ℤ (Roots L r) := by
  obtain ⟨q,hq⟩ := separating m.finite (fun _ => m.ne)
  have b := base m h hq
  have he := generation m hq
  refine ⟨_,_,b,?_,m.finite.subset b.roots,he⟩
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Submodule.span_empty] at he
  obtain ⟨v,hv⟩ := m.attained
  exact m.ne hv (show v ∈ (⊥ : Submodule ℤ V) by rw [he];exact Submodule.subset_span hv)
end
end PolarHeat.ADE
