/-
An orthogonal splitting is integral. Each period decomposes as
a sum of periods in the two groups, without taking a real span.
-/
import PolarHeat.Minimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def orthPeriods (L S : Submodule ℤ V) : Submodule ℤ V where
  carrier := {w | w ∈ L ∧ ∀ v ∈ S, ⟪v, w⟫ = 0}
  zero_mem' := ⟨L.zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨L.add_mem hu hv, fun z hz => by rw [inner_add_right, hu' z hz, hv' z hz, add_zero]⟩
  smul_mem' := by
    rintro k u ⟨hu, hu'⟩
    refine ⟨L.smul_mem k hu, fun z hz => ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hu' z hz, mul_zero]

structure Split (L S T : Submodule ℤ V) : Prop where
  eq : L = S ⊔ T
  ortho : ∀ x ∈ S, ∀ y ∈ T, ⟪x, y⟫ = 0

variable {L S T U : Submodule ℤ V} {x y : V}

lemma Split.le (h : Split L S T) : S ≤ L := h.eq ▸ le_sup_left

lemma Split.symm (h : Split L S T) : Split L T S :=
  ⟨h.eq.trans (sup_comm ..), fun a ha b hb => by rw [real_inner_comm, h.ortho b hb a ha]⟩

lemma Split.decompose (h : Split L S T) (hx : x ∈ L) :
    ∃ a ∈ S, ∃ b ∈ T, a + b = x := Submodule.mem_sup.mp (h.eq ▸ hx)

lemma Split.inter_eq (h : Split L S T) (hx : x ∈ S) (ht : x ∈ T) : x = 0 :=
  inner_self_eq_zero.mp (h.ortho x hx x ht)

lemma Split.trans {W : Submodule ℤ V} (h : Split L S T) (g : Split S U W) :
    Split L U (W ⊔ T) := by
  refine ⟨by rw [h.eq, g.eq, sup_assoc], ?_⟩
  intro a ha b hb
  obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hb
  rw [inner_add_right, g.ortho a ha w hw, h.ortho a (g.le ha) t ht, add_zero]

lemma span_ortho {A : Set V} (h : ∀ v ∈ A, ⟪v, y⟫ = 0)
    (hx : x ∈ Submodule.span ℤ A) : ⟪x, y⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact inner_zero_left _
  | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
  | smul k v _ hv => rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hv, mul_zero]

lemma split_iff (h : S ≤ L) :
    Split L S (orthPeriods L S) ↔ L ≤ S ⊔ orthPeriods L S := by
  refine ⟨fun g => g.eq.le, fun e => ⟨le_antisymm e (sup_le h ?_), ?_⟩⟩
  · exact fun _ hx => hx.1
  · exact fun v hv _ hw => hw.2 v hv

omit [InnerProductSpace ℝ V]

lemma sub_outside (hx : x ∉ S) (hy : y ∈ S) : x - y ∉ S :=
  fun h => hx (by simpa using S.add_mem h hy)

lemma sub_from_outside (hx : x ∈ S) (hy : y ∉ S) : x - y ∉ S :=
  fun h => hy (by simpa using S.sub_mem hx h)
end
end PolarHeat
