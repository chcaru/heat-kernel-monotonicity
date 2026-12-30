/-
Subdividing arbitrary translations makes their energy small. Straightening the minimum closes the entire factor orbit.
-/
import PolarHeat.ChainRigidity
import PolarHeat.ChainMinimum

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Submodule

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

variable {X : Type} [MetricSpace X] (q : M.Orbit X)
include q

set_option maxHeartbeats 500000 in
theorem Summand.closed_product (hv : v ∈ D) (hw : w ∈ D) :
    ∃ a ∈ D, M.point a = M.travel v (M.point w) := by
  obtain ⟨d⟩ := q.normal
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(‖v‖^2 + ‖w‖^2) / d.r^2)
  have hp := d.pos
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have h := (Chain.straight (M := M) (D.smul_mem (n:ℝ)⁻¹ hw) n).repeat_step
    (D.smul_mem (n:ℝ)⁻¹ hv) n
  rw [smul_inv_smul₀ hn'.ne',smul_inv_smul₀ hn'.ne',norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)] at h
  obtain ⟨f,hf,hh,hm⟩ := h.minimize
  have he : 4*f < d.r^2 := by
    have hl := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hn
    calc
      _ ≤ 4 * ((n:ℝ) * ((n:ℝ)⁻¹ * ‖v‖)^2 + n * ((n:ℝ)⁻¹ * ‖w‖)^2) := by gcongr
      _ = 4 * (‖v‖^2 + ‖w‖^2) / n := by field_simp
      _ < d.r^2 := (div_lt_iff₀ hn').mpr (by linarith)
  obtain ⟨a,ha,heq,-⟩ := Chain.rigid d s hh he hm
  exact ⟨_,D.smul_mem _ ha,heq.symm⟩

omit q [FiniteDimensional ℝ T] in
theorem Summand.commute (hv : v ∈ D) (hw : w ∈ Dᗮ) :
    Commute (M.travel v) (M.travel w) :=
  (M.travel_commute (s v hv w hw)).exp_right

theorem Summand.closed_shift (hv : v ∈ D) (hw : w ∈ D) :
    ∃ a ∈ D, q.exp a = q.move (M.travel v) (q.exp w) := by
  obtain ⟨a,ha,he⟩ := s.closed_product q hv hw
  exact ⟨a,ha,q.inj (by rw [q.image,q.action (M.travel_mem v),q.image,he])⟩

end SymmetricPair
end
end PolarHeat
