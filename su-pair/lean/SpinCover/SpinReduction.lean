/-
Lifting all rotations by pairs of reflections, with a final column reserved for the orientation.
-/
import SpinCover.SpinAlignment

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def Fixed (g : Base n) (k : ℕ) := ∀ i : Fin n, i.val < k → g.val (e i) = e i

theorem image_unit (g : Base n) (i : Fin n) : UnitVector (g.val (e i)) :=
  ⟨(g.property.1 _).symm.trans (congrArg _ (e_fixed i)),(g.val.norm_map _).trans (at_e i).length⟩

theorem step (g : Base n) (k j : Fin n) (hk : k < j) (hg : Fixed g k) :
    ∃ U : GroupEl n, blade U ∈ products n ∧ Fixed (cover U * g) (k.val + 1) := by
  by_cases he : g.val (e k) = e k
  · refine ⟨1,by rw [map_one];exact Subgroup.one_mem _,?_⟩
    rw [map_one,one_mul]
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
    · rwa [Fin.ext h]
    exact hg i h
  have hu := image_unit g k
  have hv := at_e k
  have hd := fixed_sub hu.fixed hv.fixed
  have hn := sub_ne_zero.mpr he
  have h2 := unit hd hn
  let U := rotor (Fin.pos k) (at_e j) h2
  refine ⟨U,member (Fin.pos k) (at_e j) h2,fun i hi => ?_⟩
  change rep (cover U) (g.val (e i)) = e i
  unfold U
  rw [cover_rotor]
  have ht : ⟪e j,e i⟫_ℂ = 0 := (e_inner ..).trans (if_neg (show j ≠ i by omega))
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hi|hi
  · have : i = k := Fin.ext hi
    subst i
    rw [alignment hu hv he,map_neg,orth (at_e j) ht,neg_neg]
  have hki : k ≠ i := (show i < k from hi).ne'
  have ha : ⟪g.val (e k),e i⟫_ℂ = 0 := by
    calc
      _ = ⟪g.val (e k),g.val (e i)⟫_ℂ := by rw [hg i hi]
      _ = 0 := by rw [g.val.inner_map_map,e_inner,if_neg hki]
  have hb : ⟪g.val (e k)-e k,e i⟫_ℂ = 0 := by
    rw [inner_sub_left,ha,e_inner,if_neg hki,sub_zero]
  rw [hg i hi,orth_normalized hd hn hb,map_neg,orth (at_e j) ht,neg_neg]

theorem initial (g : Base n) (j : Fin n) (k : ℕ) (hk : k ≤ j.val) :
    ∃ U : GroupEl n, blade U ∈ products n ∧ Fixed (cover U * g) k := by
  induction k with
  | zero => exact ⟨1,by rw [map_one];exact Subgroup.one_mem _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨U,hU,hu⟩ := ih (by omega)
    obtain ⟨V,hV,hv⟩ := step (cover U * g) ⟨k,by omega⟩ j hk hu
    refine ⟨V*U,by rw [map_mul];exact (products n).mul_mem hV hU,?_⟩
    rw [map_mul,mul_assoc];exact hv
end
end HeatKernel.Spin
