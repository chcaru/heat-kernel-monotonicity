/-
The fiber of minus identity consists of exactly two central points in the Clifford model.
-/
import SpinCover.SpinIntrinsic

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem over_antipode (hn : 2 ≤ n) (he : Even n) :
    ∃ g h : GroupEl n, g ≠ h ∧ ∀ y : GroupEl n, rep (cover y) = -1 ↔ y = g ∨ y = h := by
  have hn' : 0 < n := by omega
  obtain ⟨z,hz⟩ := has_deck hn'
  have hex : (SO hn).G.extra = 0 := by simp [SO,Nat.even_iff.mp he,Family.extra]
  obtain ⟨P,hP,_⟩ := (SO hn).bottom hex
  obtain ⟨g,hg⟩ := cover_onto hn' P
  refine ⟨g,z*g,?_,fun y => ?_⟩
  · intro heq
    exact hz.ne (mul_right_cancel (show z*g = 1*g by rw [one_mul]; exact heq.symm))
  have hh : rep (cover g) = -1 := (congrArg rep hg).trans hP
  rw [← hh,rep_injective.eq_iff,sheets he hz]

theorem central (hn : 0 < n) (he : Even n) (hg : rep (cover g) = -1) :
    g ∈ Subgroup.center (GroupEl n) := by
  have hh : products n ≤ Subgroup.centralizer {blade g} := by
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨u,v,_,_,h⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    apply rep_injective
    rw [rep_mul,rep_mul,h,← mul_assoc,on_vectors,hg,neg_apply,one_apply_eq_self,
      map_neg,neg_mul,neg_mul,mul_assoc,on_vectors,hg,neg_apply,one_apply_eq_self,
      map_neg,neg_mul,mul_neg,neg_neg,← mul_assoc]
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply blade_inj
  rw [map_mul,map_mul]
  exact (Subgroup.mem_centralizer_iff.mp (hh (generated hn he x)) _ (Set.mem_singleton _)).symm
end
end HeatKernel.Spin
