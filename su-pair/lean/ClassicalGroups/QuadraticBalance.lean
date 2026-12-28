/-
Quadratic energy at two adjacent sizes from the bilinear heat relation.
-/
import ClassicalGroups.TimeMoments

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {k : ℕ}

abbrev B (n : ℕ) (t z : ℝ) := bank t z (consecutive n)
abbrev M (n : ℕ) (t z : ℝ) (k : ℕ) := moment (weight (n:=n) t) total k z

theorem qsum_nn (m : Config n) : 0 ≤ qsum m := sum_nonneg fun _ _ => sq_nonneg _

theorem quad_sum (n : ℕ) (ht : 0 < t) (z : ℝ) :
    HasSum (insert (bundle (n:=n) z) qsum t) (quad n t z) :=
  (insert_sum qsum_nn (fun _ hr => (bundle_sum n hr z).summable) ht).hasSum

theorem qstep (ht : 0 < t) (n : ℕ) (z : ℝ) :
    step 2 (minor (B n t z)) (consecutive n) = quad n t z := by
  have hd : Moving (fun r => minor (B n r z)) t 0 := by
    apply minor_t
    intro k
    rw [zero_smul,add_zero]
    apply hasDerivAt_pi.mpr
    intro i
    simp only [B,bank,Pi.neg_apply,add_right_comm k 2 (consecutive n i)]
    exact moment_t ht _ z
  have he := hd (consecutive n)
  rw [zero_mul,add_zero] at he
  exact neg_injective (he.unique (laplace_time qsum_nn (fun _ hr => bundle_sum n hr z) ht))

theorem hstep (ht : 0 < t) (n : ℕ) (z : ℝ) :
    Horizontal (fun s => minor (B n t s)) z := by
  apply minor_x
  intro k
  apply hasDerivAt_pi.mpr
  intro i
  simp only [B,bank,add_right_comm k 1 (consecutive n i)]
  exact (scalar_tilts ht).deriv _ z

theorem zstep (ht : 0 < t) (n : ℕ) (z : ℝ) :
    step 1 (minor (B n t z)) (consecutive n) = M n t z 1 := by
  apply ((hstep ht n z) _).unique
  change HasDerivAt (hankel n t) _ _
  rw [hankel_eq n ht]
  exact (joint_tilts n ht).deriv 0 z

theorem vstep (ht : 0 < t) (n : ℕ) (z : ℝ) :
    step 1 (step 1 (minor (B n t z))) (consecutive n) = M n t z 2 := by
  apply ((hstep ht n z).more 1 _).unique
  simp_rw [zstep ht]
  exact (joint_tilts n ht).deriv 1 z

theorem balance (ht : 0 < t) (n : ℕ) (z : ℝ) :
    quad (n+2) t z * hankel (n+1) t z - hankel (n+2) t z * quad (n+1) t z =
    M (n+2) t z 2 * hankel (n+1) t z - 2*M (n+2) t z 1*M (n+1) t z 1 +
      hankel (n+2) t z * M (n+1) t z 2 := by
  have hh := heat_value (B (n+2) t z)
  rw [show tailBank (B (n+2) t z) = B (n+1) t z from strip_bank _ _ _] at hh
  simp only [Jets.heat,spaceJet,timeJet,vstep ht,zstep ht,qstep ht,
    show ∀ i : ℕ, minor (B i t z) (consecutive i) = hankel i t z from fun _ => rfl] at hh
  linarith

def raw (n : ℕ) (t z : ℝ) (k : ℕ) := M n t z k / hankel n t z
def unshifted (n : ℕ) (t z : ℝ) := quad n t z / hankel n t z

theorem adjacent (ht : 0 < t) (n : ℕ) (z : ℝ) :
    unshifted (n+2) t z - unshifted (n+1) t z =
    raw (n+2) t z 2 - 2*raw (n+2) t z 1*raw (n+1) t z 1 + raw (n+1) t z 2 := by
  have := hankel_pos (n+1) ht z
  have := hankel_pos (n+2) ht z
  unfold unshifted raw
  field_simp
  linarith only [balance ht n z]
end
end HeatKernel.FirstFoot.Ensemble
