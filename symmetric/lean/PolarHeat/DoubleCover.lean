/-
The A3 predicate is exactly two cosets over the simply connected lattice.
-/
import PolarHeat.ARootSpan
import PolarHeat.Parity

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
lemma two_torsion {Q : Submodule ℤ V}
    (hd : ∃ x ∈ L,x ∉ Q ∧ ∀ z ∈ L,z ∈ Q ∨ z-x ∈ Q)
    (hz : z ∈ L) : (2:ℤ) • z ∈ Q := by
  obtain ⟨x,hx,hn,hh⟩ := hd
  rcases hh z hz with he|he
  · exact Q.smul_mem _ he
  rcases hh (-z) (L.neg_mem hz) with hu|hu
  · exact Q.smul_mem _ ((Q.neg_mem_iff).mp hu)
  convert! Q.sub_mem he hu using 1
  rw [two_smul]
  abel

/-- Exactly two distinct cosets with representatives in L. -/
def DoubleCover (L Q : Submodule ℤ V) : Prop :=
  Q ≤ L ∧ ∃ x ∈ L,x ∉ Q ∧ ∀ z ∈ L,z ∈ Q ∨ z-x ∈ Q

variable {b : Fin 4 → V}

lemma Frame.twice_ne (h : Frame r b) : (2:ℤ) • b 0 ∉ coroots b := by
  have ht := h.q_small (s := {0,1}) (by decide) (by decide)
  rw [sum_pair (show (0:Fin 4) ≠ 1 by decide)] at ht
  intro he
  apply ht
  convert! (coroots b).sub_mem he (coroot b 0 1) using 1
  rw [two_smul];abel

lemma Frame.four_times (h : Frame r b) : (2:ℤ) • (2:ℤ) • b 0 ∈ coroots b := by
  have he := h.all
  rw [vertex,Fin.sum_univ_four] at he
  convert! (coroots b).add_mem (coroot b 0 1)
    ((coroots b).add_mem (coroot b 0 2) (coroot b 0 3)) using 1
  rw [two_smul,two_smul]
  rw [← add_zero (b 0 - b 1 + (b 0 - b 2 + (b 0 - b 3))),← he]
  abel

lemma Data.is_double (d : Data r m b R L) (hl : Listed b L) :
    DoubleCover L (coroots b) := by
  obtain ⟨-,hn,i,j,_,hp⟩ := hl
  have he := even_form d.lo d.hi hn hp 0
  refine ⟨d.lo,(2:ℤ) • b 0,?_,d.twice_ne,?_⟩
  · rw [he];exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  rw [he]
  exact fun _ hz => ClassicalType.parity d.four_times hz

lemma Data.of_double (d : Data r m b R L) (hl : DoubleCover L (coroots b)) :
    Listed b L := by
  have hn : L ≠ weights b := by
    intro he
    exact d.twice_ne (two_torsion hl.2 (he.symm ▸ weight b 0))
  have h₂ : (2:ℤ) • b 0 ∈ L := by
    obtain ⟨z,hz,hz',-⟩ := hl.2
    obtain ⟨a,ha⟩ := cyclic (d.hi hz) 0
    have hm : a • (2:ℤ) • b 0 ∈ coroots b := by
      rw [smul_comm]
      simpa [smul_sub] using (coroots b).sub_mem (two_torsion hl.2 hz)
        ((coroots b).smul_mem (2:ℤ) ha)
    obtain ⟨t,rfl⟩ := Deck.period_even d.four_times d.twice_ne hm
    have ht : z ∈ pairs b 0 := by
      rw [mul_comm,mul_smul] at ha
      exact Submodule.mem_sup.mpr ⟨_,ha,_,
        Submodule.smul_mem _ t (Submodule.subset_span rfl),sub_add_cancel ..⟩
    simpa using L.sub_mem hz (d.lo ((ClassicalType.parity d.four_times ht).resolve_left hz'))
  refine ⟨rfl,hn,0,1,by decide,?_⟩
  convert! L.sub_mem h₂ (d.lo (coroot b 0 1)) using 1
  rw [two_smul];abel

theorem Data.index (d : Data r m e R L) :
    Listed e L ↔ n = 4 ∧ DoubleCover L (coroots e) := by
  by_cases hn : n = 4
  · subst n
    exact ⟨fun h => ⟨rfl,d.is_double h⟩,fun h => d.of_double h.2⟩
  simp [Listed,hn]
end
end PolarHeat.TypeA
