/-
All positive times and arbitrary multiplicities for two distinct turns.
-/
import FirstFoot.DualPrincipal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {m : ℕ} {y T : ℝ}

theorem all_turns (hm : 0 < m) (hy : rotor y ≠ 1) (r : ℕ) : Good m r y := by
  induction r with
  | zero =>
    exact common_good hm fun d hd _ => (early_bank hd (principal_nonzero d 0 hy)).start
  | succ r ih =>
    exact extend_turn ih (by omega)
      (early_bank (by omega) (principal_nonzero m (r+1) hy)).start

theorem two_turn_product (hm : 0 < m) (hy : rotor y ≠ 1) (r : ℕ) :
    ∃ P : Jets.Path (m+r), ∀ t (ht : 0 < t), Roots m r (m+r+1) y ht (P.X t) :=
  (all_turns hm hy r).row (by omega)

theorem lower_exists_unique (hm : 0 < m) (ht : 0 < T) :
    ∃! Y, Lower m T Y := by
  have h := all_turns hm (rotor_ne (y := 1/2) (by norm_num) (by norm_num)) 0
  obtain ⟨U,hu⟩ := at_time ht hm (h T ht)
  exact ⟨U,(lower_iff h hm).mpr hu,fun V hv => ((lower_iff h hm).mp hv).unique hu⟩

end DualHeat

end
end HeatKernel.FirstFoot
