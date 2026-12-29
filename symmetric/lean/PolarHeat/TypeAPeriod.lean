/-
Root and weight integrality. Explicit alcove inequalities without a prior Voronoi enumeration.
-/
import PolarHeat.TypeAFrame

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma integral_span {B : Set V} (h : ∀ z ∈ B, ∃ l : ℤ, ⟪x,z⟫ = l)
    (hz : z ∈ Submodule.span ℤ B) : ∃ l : ℤ, ⟪x,z⟫ = l := by
  induction hz using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b,by rw [inner_add_right,ha,hb,Int.cast_add]⟩
  | smul a u _ hu =>
    obtain ⟨b,hb⟩ := hu
    exact ⟨a*b,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hb,Int.cast_mul]⟩

namespace Frame

variable (h : Frame r e)
include h

lemma p_int (hz : z ∈ weights e) (i j) : ∃ a : ℤ, ⟪root r e i j,z⟫ = a := by
  refine integral_span ?_ hz
  rintro _ ⟨k,rfl⟩
  refine ⟨(if i = k then 1 else 0) - (if j = k then 1 else 0),?_⟩
  simp [h.root_value]

lemma q_int (hz : z ∈ coroots e) (i) : ∃ a : ℤ, atIndex r e z i = a := by
  refine integral_span ?_ hz
  rintro _ ⟨j,k,rfl⟩
  refine ⟨(if i = j then 1 else 0) - (if i = k then 1 else 0),?_⟩
  rw [inner_sub_right]
  change atIndex r e (e j) i - atIndex r e (e k) i = _
  simp [h.gram]

lemma q_width (hx : InCell (coroots e) x) (i j) : ⟪root r e i j,x⟫ ≤ 1 := by
  by_cases hij : i = j
  · simp [diff,hij]
  have he := cell_iff.mp hx _ (coroot e i j)
  rw [h.length hij,real_inner_comm (e i - e j),inner_sub_left,h.value,h.value] at he
  rw [diff]
  apply le_of_mul_le_mul_left _ h.pos
  linarith

lemma short (hz : z ∈ weights e) (hw : ∀ i j, ⟪root r e i j,z⟫ < 2) (i j) :
    ⟪root r e i j,z⟫ ≤ 1 := by
  obtain ⟨a,ha⟩ := h.p_int hz i j
  have ht := hw i j
  rw [ha] at ht ⊢
  have hn : a < 2 := by exact_mod_cast ht
  exact_mod_cast (show a ≤ 1 by omega)

lemma q_small {s : Finset (Fin n)} (hp : 0 < s.card) (hn : s.card < n) :
    ∑ i ∈ s, e i ∉ coroots e := by
  obtain ⟨i,hi⟩ := card_pos.mp hp
  intro he
  obtain ⟨a,ha⟩ := h.q_int he i
  have ht : atIndex r e (∑ j ∈ s, e j) i = ∑ j ∈ s, atIndex r e (e j) i := inner_sum _ _ _
  rw [ht] at ha
  simp [h.gram,sum_sub_distrib,hi] at ha
  have hc : (0:ℝ) < s.card := by exact_mod_cast hp
  have hq : (s.card:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (s.card:ℝ) * (n:ℝ)⁻¹ := mul_pos hc (inv_pos.mpr h.size)
  have hu : (s.card:ℝ) * (n:ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (by linarith),one_mul];exact hq
  have e1 : (0:ℝ) < a := by linarith
  have e2 : (a:ℝ) < 1 := by linarith
  have e3 : 0 < a := by exact_mod_cast e1
  have e4 : a < 1 := by exact_mod_cast e2
  omega

end Frame
end
end PolarHeat.TypeA
