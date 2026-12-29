/-
A common perpendicular foot for all signed-coordinate simply connected exclusions.
-/
import PolarHeat.OddPoint

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def direction (f : Fin (n+1) → V) (j k) := -f 0 + f j + f k
def point (f : Fin (n+1) → V) (j k) := f 0 + (1/3:ℝ) • direction f j k

lemma Chart.edge_line (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (1/2)) : InCell (even f) (f 0 + u • direction f j k) := by
  let y := (1/2:ℝ) • (f 0 + f j + f k)
  have hb : InCell (even f) y := by
    apply h.corner_cell
    intro i
    simp only [y,entry,real_inner_smul_right,inner_add_right,h.dual]
    split_ifs <;> grind
  have ht : f 0 + u • direction f j k = (1-2*u) • f 0 + (2*u) • y := by
    unfold y direction;module
  rw [ht,cell_iff]
  intro z hz
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have ha := mul_le_mul_of_nonneg_left (cell_iff.mp (h.odd_cell 0) z hz)
    (show 0 ≤ 1-2*u by linarith [hu.2])
  have hd := mul_le_mul_of_nonneg_left (cell_iff.mp hb z hz) (mul_nonneg two_pos.le hu.1)
  linarith only [ha,hd]

lemma Chart.edge_period (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    {u : ℝ} (hc : InCell (even f) (f 0 + u • direction f j k))
    (hi : i = j ∨ i = k) : Nearest (even f) (f 0 + u • direction f j k) (f 0 + f i) := by
  rw [hc.nearest_iff (sum_mem f 0 i),norm_add_sq_real,h.size,h.size]
  simp only [direction,inner_add_left,real_inner_smul_left,inner_neg_left,inner_add_right,
    h.value,h.kronecker]
  rcases hi with rfl|rfl <;> simp [hj,hk,he,Ne.symm hj,Ne.symm hk,Ne.symm he] <;> ring

lemma Chart.foot (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    Foot (even f) (point f j k) (direction f j k) := by
  apply foot_with ({j,k} : Finset _) (fun i => f 0 + f i) (fun _ => 1/3)
  · intros;norm_num
  · simp [he];norm_num
  · simp [he,point,direction];module
  filter_upwards [Ioo_mem_nhds (show -(1/3:ℝ) < 0 by norm_num) (show (0:ℝ) < 1/6 by norm_num)]
    with s hs
  rw [point,add_assoc,← add_smul]
  have hc := h.edge_line hj hk he (u := 1/3 + s) (by constructor <;> linarith [hs.1,hs.2])
  exact ⟨hc,fun i hi => h.edge_period hj hk he hc (by simpa using hi)⟩
end
end PolarHeat.ClassicalType
