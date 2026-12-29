/-
Projecting a nonnegative direction onto a coordinate wall or a
wall relating adjacent unequal coordinates leaves it nonnegative.
-/
import PolarHeat.Frame

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} [Fintype ι] {f : ι → V} {x y : V}

def Normal (f : ι → V) (n : V) : Prop :=
  (∃ i, n = f i ∨ n = -f i) ∨ ∃ i j, i ≠ j ∧ n = f i - f j

variable {w : Mirror V}

omit [Fintype ι] in
lemma Normal.mem {n : V} (h : Normal f n) : n ∈ space f := by
  rcases h with ⟨i,rfl|rfl⟩ | ⟨i,j,-,rfl⟩
  · exact space_mem f i
  · exact (space f).neg_mem (space_mem f i)
  · exact (space f).sub_mem (space_mem f i) (space_mem f j)

omit [Fintype ι] in
lemma Mirror.tangent_zero (w : Mirror V) (x : V) : ⟪w.n,w.tangent x⟫ = 0 := by
  by_cases e : w.n = 0
  · rw [e, inner_zero_left]
  rw [Mirror.tangent, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr e)), sub_self]

omit [Fintype ι] in
private lemma unchanged (hx : x ∈ orthant f) (i : ι) (h : ⟪f i,w.n⟫ = 0) :
    0 ≤ ⟪f i,w.tangent x⟫ := by
  rw [Mirror.tangent, inner_sub_right, real_inner_smul_right, h, mul_zero, sub_zero]
  exact hx.2 i

omit [Fintype ι] in
lemma Frame.projection (h : Frame f) (hn : Normal f w.n) (hx : x ∈ orthant f) :
    w.tangent x ∈ orthant f := by
  refine ⟨(space f).sub_mem hx.1 ((space f).smul_mem _ hn.mem), fun i => ?_⟩
  have ht := w.tangent_zero x
  rcases hn with ⟨j, he|he⟩ | ⟨j,k,hjk,he⟩
  · by_cases e : i = j
    · rw [e, ← he, ht]
    · exact unchanged hx i (he ▸ h.ortho i j e)
  · by_cases e : i = j
    · rw [he, inner_neg_left, neg_eq_zero] at ht
      rw [e, ht]
    · exact unchanged hx i (by rw [he, inner_neg_right, h.ortho i j e, neg_zero])
  · rw [he, inner_sub_left, sub_eq_zero] at ht
    let t := ⟪w.n,x⟫ / ‖w.n‖ ^ 2
    have e1 : ⟪f j,w.tangent x⟫ = ⟪f j,x⟫ - t * ‖f j‖ ^ 2 := by
      unfold Mirror.tangent t
      rw [inner_sub_right, real_inner_smul_right, he, inner_sub_right,
        real_inner_self_eq_norm_sq, h.ortho j k hjk, sub_zero]
    have e2 : ⟪f k,w.tangent x⟫ = ⟪f k,x⟫ + t * ‖f k‖ ^ 2 := by
      unfold Mirror.tangent t
      rw [inner_sub_right, real_inner_smul_right, he, inner_sub_right,
        real_inner_self_eq_norm_sq, h.ortho k j hjk.symm, zero_sub, mul_neg, sub_neg_eq_add]
    have hp : 0 ≤ ⟪f j,w.tangent x⟫ := by
      rcases le_total t 0 with ha | ha
      · rw [e1]
        exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha (h.pos j).le).trans (hx.2 j))
      · rw [ht, e2]
        exact add_nonneg (hx.2 _) (mul_nonneg ha (h.pos k).le)
    by_cases ej : i = j
    · exact ej.symm ▸ hp
    by_cases ek : i = k
    · rw [ek, ← ht]; exact hp
    exact unchanged hx i (by rw [he, inner_sub_right, h.ortho i j ej, h.ortho i k ek, sub_zero])


/-- A finite list of explicit Euclidean tests suffices to build the
chamber used in the heat-flow argument. -/
def Frame.chamber [FiniteDimensional ℝ V] {L : Submodule ℤ V} {r : ℝ}
    (h : Frame f) (hr : 0 < r) (hm : ∀ z ∈ L, z ≠ 0 → 2 * r ≤ ‖z‖ ^ 2)
    (hk : ∑ i, r / ‖f i‖ ^ 2 ≤ 1) (hs : ∀ z ∈ L, z ∈ space f)
    (F : Set (Mirror V)) (hf : F.Finite) (ha : ∀ w ∈ F, w.Allowed L)
    (hn : ∀ w ∈ F, Normal f w.n) (hc : ∃ c, InteriorPoint F c)
    (hc' : ∀ x ∈ region F, ∀ i, ⟪f i,x⟫ ∈ Set.Icc (0 : ℝ) r) : Chamber L where
  W := space f
  F := F
  P := orthant f
  finite := hf
  interior := hc
  supported := hs
  normals w hw := (hn w hw).mem
  allowed := ha
  cone := orthant_closed _
  inside _ h := h.1
  scale _ hx := orthant_scale hx
  acute _ hx _ hy := h.acute hx hy
  along _ hx hw := ⟨hw, fun i => (hc' _ hx i).1⟩
  project w hw _ hx := h.projection (hn w hw) hx
  size := ⟨r, hr, hm, fun x hx hw => h.size hr hk hw (hc' x hx)⟩
end
end PolarHeat
