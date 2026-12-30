/-
Certify the whole signed edge, its incident hyperplanes and its perpendicular foot.
-/
import PolarHeat.EdgeStratum
import PolarHeat.SignedCoroots

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Stratum Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ}

variable {n : ℕ} {f : Fin (n+1) → V} {i j : Fin (n+1)} {r s l m : ℝ}

lemma Chart.perpendicular (h : Chart r f) (hi : i ≠ 0) (hj : j ≠ 0) (he : i ≠ j) :
    ⟪point f i j,direction f i j⟫ = 0 := by
  simp only [point,direction,inner_add_left,inner_add_right,inner_neg_left,
    inner_neg_right,real_inner_smul_left,h.value,h.kronecker]
  simp [hi,hj,he,Ne.symm hi,Ne.symm hj,Ne.symm he]
  ring

lemma Chart.two_sided (h : Chart r f) (hi : i ≠ 0) (hj : j ≠ 0) (he : i ≠ j) :
    Exceptional.Edge (even f) (point f i j) (direction f i j) := by
  filter_upwards [Ioo_mem_nhds (show -(1/3:ℝ) < 0 by norm_num) (show (0:ℝ) < 1/6 by norm_num)]
    with t ht
  rw [point,add_assoc,← add_smul]
  exact h.edge_line hi hj he (by constructor <;> linarith [ht.1,ht.2])

set_option maxHeartbeats 800000 in
lemma Family.line (h : Family r s 0 m f R) (hc : CentralForm R (corootSpan R))
    (hi : i ≠ 0) (hj : j ≠ 0) (he : i ≠ j) :
    Line R (point f i j) (direction f i j) := by
  have hq : corootSpan R = even f := by simpa [base] using h.lattice hc.toSimple
  refine of_edge hc (by rw [hq];exact h.toChart.two_sided hi hj he) ?_
  rw [h.check hc.toSimple (zero_test _ _)]
  refine ⟨fun _ k => ?_,fun hp => (lt_irrefl _ hp).elim,fun k l hk => ?_⟩
  · simp only [preservesZero,point,direction,inner_add_right,inner_neg_right,
      real_inner_smul_right,h.dual]
    split_ifs <;> grind
  rw [show rescale r (f k - f l) = rescale r (f k) - rescale r (f l) from smul_sub ..,
    show rescale r (f k + f l) = rescale r (f k) + rescale r (f l) from smul_add ..]
  simp only [preservesZero,point,direction,inner_add_left,inner_sub_left,
    inner_add_right,inner_neg_right,real_inner_smul_right,h.dual]
  split_ifs <;> grind
end
end PolarHeat.ClassicalType
