/-
Explicit smooth maps identifying every small nonzero group orbit with the projector Grassmannian.
-/
import ClassicalGroups.SpecialOrbit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

open MetricHeat

variable {g a : SU n}

variable {τ : ℝ}


def Identified (k : ℕ) (C : Set (SU n)) : Prop :=
  ∃ f g : Mat n → Mat n, ContDiff ℝ ∞ f ∧
    f '' Grass n k = (fun a : SU n => a.val) '' C ∧
    (∀ X ∈ Grass n k, g (f X) = X) ∧
    ∀ a ∈ C, ContDiffAt ℝ ∞ g a.val ∧ f (g a.val) = a.val

theorem identified (L : Law F S) (hr : L.r s ≠ 0)
    (hc : ∀ X ∈ sheet L s, NormalCoords b X) :
    Identified S.card (members b L s) := by
  obtain ⟨hf,hg,hl,hb,he⟩ := projector_model S hr
  refine ⟨push b ∘ affine n S.card (L.r s),firstSpace n S.card (L.r s) ∘ pull b,
    ((push_smooth b).of_le (by simp)).comp hf,?_,?_,?_⟩
  · rw [Set.image_comp,he]
    ext Y
    constructor
    · rintro ⟨X,hx,rfl⟩
      have ht := sheet_tangent L (s := s) hx
      exact ⟨patch b _ ht,⟨_,hx,(patch_val _ _).symm⟩,patch_val _ _⟩
    rintro ⟨_,h,rfl⟩
    exact h
  · intro X hx
    have hi : affine n S.card (L.r s) X ∈ sheet L s := by
      rw [sheet,← he];exact Set.mem_image_of_mem _ hx
    simp only [Function.comp_apply,(hc _ hi).left.self_of_nhds,hl _]
  rintro a ⟨X,hx,he'⟩
  rw [← he']
  refine ⟨hg.contDiffAt.comp _ ((hc X hx).analytic.of_le (by simp)),?_⟩
  simp only [Function.comp_apply,hb _,(hc X hx).left.self_of_nhds]

theorem class_in (L : Law F S) (b : Fin n) (V : Set (SU n)) (hv : V ∈ 𝓝 (scalar b 1)) :
    ∀ᶠ s in 𝓝 0, members b L s ⊆ V := by
  have hv' : V ∈ comap (fun a : SU n => a.val) (𝓝 (scalar b 1).val) := by
    have hE : 𝓝 (scalar b 1) = comap (fun a : SU n => a.val) (𝓝 (scalar b 1).val) :=
      nhds_subtype (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Mat n)) _
    rwa [← hE]
  obtain ⟨W,hw,hs⟩ := Filter.mem_comap.mp hv'
  have hp := (push_smooth b).continuous.tendsto 0
  rw [push_zero] at hp
  filter_upwards [sheet_small L (hp.eventually hw)] with s he
  rintro g ⟨X,hx,hg⟩
  apply hs
  change g.val ∈ W
  rw [← hg];exact he _ hx

theorem exclude (L : Law F S) (hr : L.r s ≠ 0) (hc : ∀ X ∈ sheet L s, NormalCoords b X) :
    scalar b 1 ∉ members b L s := by
  have he := members_iff (g := scalar b 1) hc (by simp)
  rw [pull_base] at he
  exact fun h => sheet_zero L hr (he.mp h)


theorem member_relation (b : Fin n) (L : Law F S) (M : Law F T) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → active (balanced T) s →
      ((S.card = T.card → members b L s = members b M s) ∧
      (S.card ≠ T.card → Disjoint (members b L s) (members b M s))) := by
  filter_upwards [sheet_eq L M,sheet_coords b L,sheet_coords b M] with s he hl hm
  intro ha hb
  obtain ⟨he,hd⟩ := he ha hb
  refine ⟨fun h => by rw [members,members,he h],fun h => Set.disjoint_left.mpr ?_⟩
  rintro g ⟨X,hx,hX⟩ ⟨Y,hy,hY⟩
  have hh := (push_eq (hl _ hx) (hm _ hy)).mp (hX.trans hY.symm)
  exact Set.disjoint_left.mp (hd h) hx (hh ▸ hy)
end
end HeatKernel.FirstFoot.Branches
