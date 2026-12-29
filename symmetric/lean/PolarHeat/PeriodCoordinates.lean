/-
Recover the centered trace-zero chart from a longest path without choosing a standard lattice.
-/
import PolarHeat.PeriodShape
import PolarHeat.FlatRay
import PolarHeat.ABand

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


open PDE FlatLaw

omit [InnerProductSpace ℝ V] in
lemma differences (p : ℕ → V) (hi : i ≤ n) (hj : j ≤ n) :
    p i - p j ∈ Submodule.span ℤ (nodes p n) := by
  have h (k) (hk : k ≤ n) : p k - p 0 ∈ Submodule.span ℤ (nodes p n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : step p k ∈ Submodule.span ℤ (nodes p n) := Submodule.subset_span ⟨k,hk,rfl⟩
      simpa only [step,sub_add_sub_cancel] using Submodule.add_mem _ he (ih (by omega))
  simpa using Submodule.sub_mem _ (h i hi) (h j hj)

def shifted (p : ℕ → V) (n : ℕ) (v : V) (i : Fin (n+1)) := p i - v

omit [InnerProductSpace ℝ V] in
lemma shifted_lattice (p : ℕ → V) (n : ℕ) (v : V) :
    Submodule.span ℤ (nodes p n) = TypeA.coroots (shifted p n v) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,(hi : i < n),rfl⟩
    simpa [shifted,step] using
      TypeA.coroot (shifted p n v) ⟨i+1,by omega⟩ ⟨i,by omega⟩
  rintro _ ⟨i,j,rfl⟩
  simpa [shifted] using differences p (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)

lemma full_span [DiscreteTopology L] [IsZLattice ℝ L] (h : L ≤ (Submodule.span ℝ S).restrictScalars ℤ) :
    Submodule.span ℝ S = ⊤ := by
  apply top_unique
  rw [← IsZLattice.span_top (L := L) (K := ℝ)]
  exact Submodule.span_le.mpr h

lemma centered (e : Fin n → V) (hn : 0 < (n:ℝ)) (hr : 0 < r)
    (hs : ∑ i,e i = 0) (hd : ∀ i j, i ≠ j → ‖e i-e j‖^2 = 2*r) (i j) :
    TypeA.atIndex r e (e j) i = (if i = j then 1 else 0) - 1/(n:ℝ) := by
  have h (i) : (n:ℝ)*‖e i‖^2 + ∑ k,‖e k‖^2 = n*(2*r)-2*r := by
    have h₁ (k) : ‖e i-e k‖^2 = 2*r - if i = k then 2*r else 0 := by
      split
      · subst k;simp
      simp [hd i k ‹_›]
    have h₂ := sum_congr (s₁ := univ) rfl (fun k _ => h₁ k)
    simp only [norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,← mul_sum,
      ← inner_sum,hs,inner_zero_right,mul_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_ite_eq,mem_univ,if_true] at h₂
    linarith [h₂]
  have he (j) : ‖e j‖^2 = ‖e i‖^2 := by
    apply mul_left_cancel₀ hn.ne'
    linarith [h i,h j]
  have hv := h i
  simp_rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  rw [TypeA.atIndex,rescale,real_inner_smul_left]
  split
  · subst j
    rw [real_inner_self_eq_norm_sq]
    field_simp
    linarith
  have hh := hd i j ‹_›
  rw [norm_sub_sq_real,he j] at hh
  field_simp
  nlinarith [congrArg (fun z : ℝ => n*z) hh]

lemma Chain.letterA [FiniteDimensional ℝ V] (c : Chain S r p n) (hr : 0 < r) (hn : 3 ≤ n)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : L = Submodule.span ℤ (nodes p n)) :
    RayRise L := by
  let u := fun i : Fin (n+1) => p i
  let v := (↑(n+1:ℕ):ℝ)⁻¹ • ∑ i,u i
  let e := shifted p n v
  have h : L = TypeA.coroots e := hL.trans (shifted_lattice ..)
  have hp : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  have he : TypeA.Frame r e := by
    refine ⟨by omega,hr,centered e hp hr ?_ ?_,full_span (L := L) ?_⟩
    · change ∑ i,(u i - v) = 0
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
      unfold v
      rw [smul_inv_smul₀ hp.ne',sub_self]
    · intro i j hn
      simp only [e,shifted,sub_sub_sub_cancel_right]
      exact c.side _ (by omega) _ (by omega) (fun h => hn (Fin.ext h))
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.subset_span (Set.mem_range_self j))
  have hv : TypeA.Weights r 0 e emptyRoots := ⟨he,le_rfl,fun _ _ _ => by simp [mass]⟩
  clear hL
  subst L
  obtain ⟨_,_,d,p⟩ := packet (TypeA.coroots e)
  exact p.ray (hv.rise d)
end
end PolarHeat.ADE
