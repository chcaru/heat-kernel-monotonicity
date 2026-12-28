/-
Unconditional spectral moments of the entire determinant. The pole is
x = 1 and the ground energy is subtracted in the Casimir exponent.
-/
import ClassicalGroups.Weyl

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ}

def eigen (K : Fin r → ℕ) := G.energy K - G.energy (@Fin.val r)

theorem eigen_nn {K : Fin r → ℕ} (h : StrictMono K) : 0 ≤ G.eigen K := by
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro i _
  apply G.rate_mono.monotone
  let z : Fin r := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hz := increasing_gap h z i (Nat.zero_le _)
  have : z.val = 0 := rfl
  omega

theorem spectral_det (K : Fin r → ℕ) (ht : 0 < t) :
    (Matrix.of fun i j : Fin r => G.mean fun x => G.mode (K i) x * G.scalar j.rev t x).det =
    exp (-G.energy K * t) * G.timeDet K := by
  have he : exp (-G.energy K * t) = ∏ i, exp (-G.rate (K i) * t) := by
    rw [energy,← exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [he,timeDet,← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [show (fun x => G.mode (K i) x * G.scalar j.rev t x) =
       fun x => G.scalar j.rev t x * G.mode (K i) x from funext fun _ => mul_comm ..,
       scalar_mode _ _ _ ht,multiplier]
  ring

theorem radial_spectral (K : Fin r → ℕ) (ht : 0 < t) :
    G.weyl (fun x => G.radial t x * G.character K x) =
      exp (-G.eigen K * t) * G.character K 1 := by
  let g := fun i : Fin r => G.scalar i.rev t
  have he (x : Coord r) :
      delta x ^ 2 * (G.radial t x * G.character K x) =
      G.factor r t * (G.alternant K x * (Matrix.of fun i j => g i (x j)).det) := by
    rw [← G.character_delta, mul_left_comm (G.factor r t),← G.radial_alternant ht]
    ring
  simp only [weyl,he,alternant]
  rw [G.sample_smul,G.sample_pair (f := fun i => G.mode (K i)) (g := g)
    (fun i => G.mode_cont _) (fun i => G.scalar_cont _ ht)]
  unfold g
  rw [G.spectral_det K ht,mul_left_comm (r.factorial:ℝ),G.time_mass,character_pole,factor,
    eigen,neg_sub,sub_mul,exp_sub,neg_mul,exp_neg]
  have hh := G.mass_pos r
  have hg := G.ground_pos r
  field_simp

theorem radial_mass (r : ℕ) (ht : 0 < t) : G.weyl (G.radial (r := r) t) = 1 := by
  have h := G.radial_spectral (@Fin.val r) ht
  simp only [character_base,eigen,sub_self,neg_zero,zero_mul,exp_zero,one_mul] at h
  simp_rw [mul_comm _ (G.baseCoeff r)] at h
  rw [weyl_smul] at h
  exact mul_left_cancel₀ (G.baseCoeff_pos r).ne' (h.trans (mul_one _).symm)
end Family
end
end HeatKernel.ClassicalGroups
