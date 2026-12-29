/-
The cyclic quotient calculation, including the index-two form of A₃.
-/
import PolarHeat.TypeAShort
import PolarHeat.DiagonalPair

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


omit [InnerProductSpace ℝ V] in
lemma cyclic (hz : z ∈ weights e) (i : Fin n) :
    ∃ a : ℤ, z - a • e i ∈ coroots e := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact ⟨1, by simpa using coroot e j i⟩
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b,by rw [add_smul,add_sub_add_comm];exact (coroots e).add_mem ha hb⟩
  | smul a u _ hu =>
    obtain ⟨b,hb⟩ := hu
    exact ⟨a*b,by rw [mul_smul,← smul_sub];exact (coroots e).smul_mem a hb⟩

def pairs (e : Fin n → V) (i : Fin n) := coroots e ⊔ Submodule.span ℤ {(2:ℤ) • e i}

omit [InnerProductSpace ℝ V] in
lemma even_form (lo : coroots e ≤ L) (hi : L ≤ weights e) (hn : L ≠ weights e)
    (hp : e j + e k ∈ L) (i : Fin n) : L = pairs e i := by
  have h₁ : e i ∉ L := fun h => hn (full lo hi h)
  have h₂ : (2:ℤ) • e i ∈ L := by
    convert! L.add_mem hp (L.add_mem (lo (coroot e i j)) (lo (coroot e i k))) using 1
    rw [two_smul]; abel
  have hh : (2:ℤ) • e i ∈ pairs e i :=
    (show Submodule.span ℤ {(2:ℤ) • e i} ≤ pairs e i from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
  refine le_antisymm ?_ (sup_le lo (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₂)))
  intro z hz
  obtain ⟨a,ha⟩ := cyclic (hi hz) i
  have ht := L.sub_mem hz (lo ha)
  rw [sub_sub_cancel] at ht
  obtain ⟨b,rfl⟩ := Deck.period_even h₂ h₁ ht
  have he : z-(2*b) • e i ∈ pairs e i :=
    (show coroots e ≤ pairs e i from le_sup_left) ha
  rw [mul_comm,mul_smul] at he
  simpa using (pairs e i).add_mem he ((pairs e i).smul_mem b hh)
end
end PolarHeat.TypeA
