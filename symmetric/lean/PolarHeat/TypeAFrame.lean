/-
Trace-zero coordinates of type A and the allowed interval of period lattices, at arbitrary scale.
-/
import PolarHeat.PositiveForms
import PolarHeat.CentralTests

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


def root (r : ℝ) (e : Fin n → V) (i j : Fin n) := rescale r (e i - e j)

def atIndex (r : ℝ) (e : Fin n → V) (x : V) (i : Fin n) := ⟪rescale r (e i),x⟫

def coroots (e : Fin n → V) := Submodule.span ℤ {z | ∃ i j, z = e i - e j}

def weights (e : Fin n → V) := Submodule.span ℤ (Set.range e)

structure Frame (r : ℝ) (e : Fin n → V) : Prop where
  rank : 4 ≤ n
  pos : 0 < r
  gram : ∀ i j, atIndex r e (e j) i = (if i = j then 1 else 0) - 1/(n:ℝ)
  spans : space e = ⊤

structure Data (r m : ℝ) (e : Fin n → V) (R : ι → Factor V) (L : Submodule ℤ V) : Prop
    extends Frame r e where
  lo : coroots e ≤ L
  hi : L ≤ weights e
  mult : 0 < m
  roots : ∀ g : V → ℝ, Function.Even g → g 0 = 0 →
    mass R g = m/2 * ∑ i, ∑ j, g (root r e i j)

omit [InnerProductSpace ℝ V] in
lemma coroot (e : Fin n → V) (i j) : e i - e j ∈ coroots e :=
  Submodule.subset_span ⟨i,j,rfl⟩

omit [InnerProductSpace ℝ V] in
lemma weight (e : Fin n → V) (i) : e i ∈ weights e :=
  Submodule.subset_span (Set.mem_range_self i)

lemma diff (r : ℝ) (e : Fin n → V) (x : V) (i j) :
    ⟪root r e i j,x⟫ = atIndex r e x i - atIndex r e x j := by
  simp [root,atIndex,rescale,smul_sub,inner_sub_left]

namespace Frame

variable (h : Frame r e)
include h

lemma rank_real : 4 ≤ (n:ℝ) := by exact_mod_cast h.rank

lemma size : 0 < (n:ℝ) := by linarith [h.rank_real]

lemma value (x : V) (i) : ⟪e i,x⟫ = r * atIndex r e x i := by
  rw [atIndex,rescale,real_inner_smul_left,mul_inv_cancel_left₀ h.pos.ne']

lemma vanishes (he : ∀ i, atIndex r e x i = 0) : x = 0 := by
  have ha (y) (hy : y ∈ space e) : ⟪y,x⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [h.value,he,mul_zero]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left,hu,hv,zero_add]
    | smul c v _ hv => rw [real_inner_smul_left,hv,mul_zero]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (ha x (by rw [h.spans];trivial))

lemma coord_ext (he : ∀ i, atIndex r e x i = atIndex r e y i) : x = y := by
  apply sub_eq_zero.mp
  apply h.vanishes
  intro i
  exact (inner_sub_right ..).trans (sub_eq_zero.mpr (he i))

lemma coord_sum (x : V) : ∑ i, atIndex r e x i = 0 := by
  have hs : ∑ i, e i = 0 := by
    apply h.vanishes
    intro j
    have ht : atIndex r e (∑ i, e i) j = ∑ i, atIndex r e (e i) j := inner_sum _ _ _
    rw [ht]
    simp [h.gram,sum_sub_distrib,h.size.ne']
  simp only [atIndex,rescale,real_inner_smul_left,← mul_sum,← sum_inner,hs,inner_zero_left,mul_zero]

lemma root_value (i j k) :
    ⟪root r e i j,e k⟫ = (if i = k then 1 else (0:ℝ)) - (if j = k then 1 else 0) := by
  rw [diff,h.gram,h.gram]
  ring

lemma length (hne : i ≠ j) : ‖e i - e j‖^2 = 2*r := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    h.value,h.value,h.value,h.value,h.gram,h.gram,h.gram,h.gram]
  simp [hne,hne.symm]
  ring

end Frame
end
end PolarHeat.TypeA
