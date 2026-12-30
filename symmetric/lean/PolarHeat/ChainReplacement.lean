/-
Replace a pair by equal half-steps and rotate the remaining straight tail without moving the endpoint.
-/
import PolarHeat.TransvectionChain
import PolarHeat.CommutingSummand

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

variable {M} {D : Submodule ℝ T} {n j : ℕ} {x y : H} {e f r : ℝ}
namespace Chain

theorem alternate {a b c : T} [FiniteDimensional ℝ T] (s : M.Summand D)
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (he : M.point c = M.travel a (M.point b)) (n : ℕ) :
    M.Chain D (n+1+1) (M.travel a (M.point (((n+1:ℕ):ℝ) • b)))
      (‖c‖^2 / 2 + n * ‖b‖^2) := by
  let U := star (M.travel c) * (M.travel a * M.travel b)
  have hu : U ∈ M.K := M.relative_K he
  have hi := (straight (M := M) (s.relative he ha hb hc hb) n).repeat_step
    (D.smul_mem (2:ℝ)⁻¹ hc) 2
  have hU : M.travel c * U = M.travel a * M.travel b := by
    unfold U
    rw [← mul_assoc,(M.unitary (M.travel_mem c)).1,one_mul]
  have hg : M.point (((n+1:ℕ):ℝ) • b) = M.travel b (M.point ((n:ℝ) • b)) := by
    rw [Nat.cast_succ,add_smul,one_smul,add_comm]
    exact M.point_add (by rw [map_smul]; exact (Commute.refl _).smul_right _)
  change M.Chain D (n+2) (M.travel (((2:ℕ):ℝ) • (2:ℝ)⁻¹ • c)
    (M.point ((n:ℝ) • M.action U b)))
    (((2:ℕ):ℝ) * ‖(2:ℝ)⁻¹ • c‖^2 + n * ‖M.action U b‖^2) at hi
  rw [Nat.cast_ofNat,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),← map_smul,
    M.point_action hu,← mul_apply_eq_comp,hU,M.action_norm hu,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹),
    show 2 * ((2:ℝ)⁻¹ * ‖c‖)^2 = ‖c‖^2/2 by ring] at hi
  rw [hg]
  exact hi

end Chain

end SymmetricPair
end
end PolarHeat
