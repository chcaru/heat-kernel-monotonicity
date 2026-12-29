/-
The common edge of type A as a barycentric contact, including all ranks and arbitrary scales.
-/
import PolarHeat.FullA
import PolarHeat.FootRise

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


def direction (e : Fin n → V) (j) := -(n:ℝ) • e j

def point (e : Fin n → V) (i j) := -e i - (1/((n:ℝ)-1)) • e j

namespace Frame
variable (h : Frame r e)
include h

lemma line_cell (hij : i ≠ j) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    InCell (coroots e) (-e i-u • e j) := by
  apply h.cell
  intro k l
  rw [inner_sub_right,inner_neg_right,real_inner_smul_right,h.root_value,h.root_value]
  split_ifs <;> grind

lemma line_period (hij : i ≠ j) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≠ j) : Nearest (coroots e) (-e i-u • e j) (e k-e i) := by
  have hc := h.line_cell hij hu
  by_cases hi : k = i
  · rw [hi,sub_self];exact hc
  rw [hc.nearest_iff (coroot e k i),h.length hi,inner_sub_left,inner_neg_left,
    real_inner_smul_left,inner_sub_right,inner_sub_right,h.value,h.value,h.value,h.value,
    h.gram,h.gram,h.gram,h.gram,if_neg (Ne.symm hi),if_pos rfl,if_neg (Ne.symm hk),if_neg
    (Ne.symm hij)]
  ring

lemma average (i j) : ∑ k ∈ univ.erase j, (1/((n:ℝ)-1)) • (e k-e i) = point e i j := by
  have hn : 1 ≤ n := by have := h.rank;omega
  have hs := sum_erase_add univ e (mem_univ j)
  rw [show (∑ k,e k) = 0 from h.all] at hs
  rw [← smul_sum,sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,eq_neg_of_add_eq_zero_left hs,
    ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub hn,Nat.cast_one,smul_sub,smul_smul,
    one_div,inv_mul_cancel₀ (by linarith [h.rank_real] : (n:ℝ)-1 ≠ 0),one_smul,point]
  rw [one_div,smul_neg]
  abel

lemma foot (hij : i ≠ j) : Foot (coroots e) (point e i j) (direction e j) := by
  have hr : 0 < (n:ℝ)-1 := by linarith [h.rank_real]
  have ha : 0 < 1/((n:ℝ)-1) := by positivity
  have hb : 1/((n:ℝ)-1) < 1 := (div_lt_one hr).mpr (by linarith [h.rank_real])
  apply foot_with (univ.erase j) (fun k => e k-e i) (fun _ => 1/((n:ℝ)-1))
  · exact fun _ _ => ha.le
  · rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by have := h.rank;omega),Nat.cast_one,one_div,mul_inv_cancel₀ hr.ne']
  · exact h.average _ _
  have hc : Tendsto (fun s : ℝ => 1/((n:ℝ)-1)+s*n) (𝓝 0) (𝓝 (1/((n:ℝ)-1))) := by
    simpa using! ((continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun s : ℝ => 1/((n:ℝ)-1)+s*n)).tendsto 0)
  filter_upwards [hc.eventually (Icc_mem_nhds ha hb)] with s hs
  rw [show point e i j + s • direction e j = -e i-(1/((n:ℝ)-1)+s*n) • e j by
    unfold point direction; module]
  exact ⟨h.line_cell hij hs,fun k hk => h.line_period hij hs (mem_erase.mp hk).1⟩

end Frame
end
end PolarHeat.TypeA
