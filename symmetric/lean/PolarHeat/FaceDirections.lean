/-
Active mirrors, tangent lines and approaches from the interior.
No independence of normals or positive multiplicity is assumed.
-/
import PolarHeat.Drift
import PolarHeat.Fold

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {F : Set (Mirror V)} {x c p : V}

def Tangent (F : Set (Mirror V)) (x p : V) : Prop :=
  ∀ w ∈ F, ⟪w.n,x⟫ = w.cut → ⟪w.n,p⟫ = 0

lemma inward (hf : F.Finite) (hx : x ∈ region F) {v : V}
    (hv : ∀ w ∈ F, ⟪w.n,x⟫ = w.cut → 0 < ⟪w.n,v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, InteriorPoint F (x + t • v) := by
  unfold InteriorPoint
  rw [eventually_all_finite hf]
  intro w hw
  rcases (hx w hw).eq_or_lt with he | he
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_right, real_inner_smul_right, he]
    exact lt_add_of_pos_right _ (mul_pos (show 0 < t from ht) (hv _ hw he.symm))
  have h : Continuous (fun t : ℝ => ⟪w.n,x + t • v⟫) := by fun_prop
  exact (h.continuousAt (x := 0) |>.continuousWithinAt).eventually
    (lt_mem_nhds (by simpa using he : w.cut < ⟪w.n,x + (0 : ℝ) • v⟫))

lemma approach (hf : F.Finite) (hx : x ∈ region F) (hc : InteriorPoint F c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, InteriorPoint F (x + t • (c-x)) :=
  inward hf hx fun w hw he => by rw [inner_sub_right, he]; exact sub_pos.mpr (hc w hw)

lemma Tangent.along (hp : Tangent F x p) (hf : F.Finite) (hx : x ∈ region F) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • p ∈ region F := by
  change ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ F, w.Holds (x + t • p)
  rw [eventually_all_finite hf]
  intro w hw
  rcases (hx w hw).eq_or_lt with he | he
  · apply Eventually.of_forall
    intro t
    rw [Mirror.Holds, inner_add_right, real_inner_smul_right, hp _ hw he.symm, mul_zero, add_zero]
    exact he.le
  have h : Continuous (fun t : ℝ => ⟪w.n,x + t • p⟫) := by fun_prop
  exact (h.continuousAt.eventually (lt_mem_nhds
    (by simpa using he : w.cut < ⟪w.n,x + (0 : ℝ) • p⟫))).mono fun _ e => e.le

def Regular (F : Set (Mirror V)) (r : Factor V) : Prop :=
  ∀ y, InteriorPoint F y → ¬r.Singular y

lemma Regular.inward_ne {r : Factor V} (h : Regular F r) (hx : r.Singular x)
    {v : V} (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, InteriorPoint F (x + t • v)) : ⟪r.a,v⟫ ≠ 0 := by
  obtain ⟨t,ht⟩ := hi.exists
  intro e
  apply h _ ht
  rw [Factor.Singular, Factor.phase_add, e, mul_zero, mul_zero, add_zero]
  exact hx

lemma Regular.tangent {r : Factor V} (h : Regular F r) (hf : F.Finite)
    (hx : x ∈ region F) (hc : InteriorPoint F c) (hp : Tangent F x p)
    (hs : r.Singular x) : ⟪r.a,p⟫ = 0 := by
  by_contra hn
  let b := ⟪r.a,c-x⟫ / ⟪r.a,p⟫
  have he (w : Mirror V) (hw : w ∈ F) (hw' : ⟪w.n,x⟫ = w.cut) :
      0 < ⟪w.n,c-x - b • p⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hp _ hw hw', mul_zero, sub_zero, inner_sub_right, hw']
    exact sub_pos.mpr (hc _ hw)
  apply h.inward_ne hs (inward hf hx he)
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hn, sub_self]
end
end PolarHeat.PDE
