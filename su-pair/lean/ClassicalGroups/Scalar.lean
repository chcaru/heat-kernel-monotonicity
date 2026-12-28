/-
Scalar heat jets. Uniform integrability and the exact inverse transform
give the projection onto each frequency at every positive time.
-/
import ClassicalGroups.Transform

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {t : ℝ}

def scalar (i : ℕ) (t : ℝ) := powerSeries (fun k => G.scale k * G.amplitude i k t)

theorem scalar_rapid (i : ℕ) (ht : 0 < t) :
    Rapid (fun k => G.scale k * G.amplitude i k t) := by
  have h : (Fin.rev (0 : Fin (i+1))).val = i := by simp [Fin.rev]
  have hh := G.decay_coefficients (i+1) ht 0
  simpa only [coefficients, block,h] using hh

theorem scalar_cont (i : ℕ) (ht : 0 < t) : Continuous (G.scalar i t) := by
  let a := fun k => G.scale k * G.amplitude i k t
  let v := fun (x : ℝ) (_ : Fin 1) => x
  have h : G.scalar i t = fun x => divided a (v x) 0 := by
    funext x
    simp [scalar,powerSeries,divided,v,a]
  rw [h]
  have hc : Continuous (fun y : Coord 1 => divided a y 0) :=
    continuous_iff_continuousAt.mpr fun y => ((G.scalar_rapid i ht).analytic 0 y).continuousAt
  exact hc.comp (show Continuous v by unfold v; fun_prop)

theorem scalar_eq (i : ℕ) (t z : ℝ) :
    G.scalar i t z = ∑' k, G.q k z * G.amplitude i k t := by
  unfold scalar powerSeries
  exact tsum_congr fun k => by unfold q; ring

theorem scalar_series (i : ℕ) (ht : 0 < t) (z : ℝ) :
    HasSum (fun j => G.multiplier i j t * G.mode j z) (G.scalar i t z) := by
  rw [scalar_eq]
  refine G.transform i ht (v := fun k => G.q k z) (B := 1 + 6 * ‖z‖) (by simp) ?_
  intro k
  rw [q,norm_mul,Real.norm_of_nonneg (G.scale_pos _).le,norm_pow]
  refine (mul_le_mul_of_nonneg_right (G.scale_bound k) (by positivity : 0 ≤ ‖z‖^k)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

theorem scalar_hasSum (i : ℕ) (ht : 0 < t) (z : ℝ) :
    HasSum (fun k => G.q k z * G.amplitude i k t) (G.scalar i t z) := by
  rw [scalar_eq]
  suffices Summable (fun k => G.q k z * G.amplitude i k t) from this.hasSum
  apply Summable.of_norm_bounded (G.scalar_rapid i ht ‖z‖ (norm_nonneg z))
  intro k
  simp only [q,norm_mul,norm_pow]
  exact le_of_eq (by ring)

theorem q_bound (k : ℕ) (u : ℝ) : ‖G.q k (point u)‖ ≤ 6^k := by
  rw [q,norm_mul,norm_pow,Real.norm_of_nonneg (G.scale_pos k).le,
    Real.norm_of_nonneg (point_mem _).1]
  exact (mul_le_of_le_one_right (G.scale_pos k).le
    (pow_le_one₀ (point_mem u).1 (point_mem u).2)).trans (G.scale_bound k)


theorem scalar_pair (i : ℕ) (ht : 0 < t) (f : ℝ → ℝ) (hf : Continuous f) :
    G.mean (fun x => G.scalar i t x * f x) =
      ∑' k, G.mean (fun x => G.q k x * f x) * G.amplitude i k t := by
  let W := fun u : Angle => G.weight u * f (point u)
  have hc : Continuous W := by unfold W; fun_prop
  let F := fun k (u : Angle) => W u * (G.q k (point u) * G.amplitude i k t)
  let H := fun u : Angle => W u * G.scalar i t (point u)
  have ha := G.amplitude_weight i ht (show (0:ℝ) ≤ 6 by norm_num)
  have h := hasSum_integral_of_dominated_convergence (F := F) (f := H) (μ := arcMeasure)
    (fun k u => ‖W u‖ * (6^k * ‖G.amplitude i k t‖))
    (fun k => (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable)
    (fun k => ae_of_all _ fun u => by
      simp only [F,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (G.q_bound k _) (norm_nonneg _)) (norm_nonneg _))
    (ae_of_all _ fun u => ha.mul_left _)
    (by
      simp_rw [tsum_mul_left]
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun u => (G.scalar_hasSum i ht (point u)).mul_left (W u))
  have he : G.mean (fun x => G.scalar i t x * f x) = (∫ u, H u ∂arcMeasure) / π := by
    unfold mean
    congr 1
    exact integral_congr_ae (ae_of_all _ fun u => by unfold H W; ring)
  rw [he,← (h.div_const π).tsum_eq]
  apply tsum_congr
  intro k
  rw [mean,div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u => by unfold F W; ring)

theorem scalar_mode (i j : ℕ) (ht : 0 < t) :
    G.mean (fun x => G.scalar i t x * G.mode j x) =
      G.mode j 1 * G.multiplier i j t := by
  rw [scalar_pair _ i ht _ (G.mode_cont _),← dual_sum _ i j ht,← tsum_mul_left]
  exact tsum_congr fun k => by rw [mode_mean]; ring

theorem radial_alternant {r : ℕ} (ht : 0 < t) (x : Coord r) :
    delta x * G.radial t x = G.factor r t *
    (Matrix.of fun i j : Fin r => G.scalar i.rev t (x j)).det := by
  rw [radial,mul_left_comm,(G.decay_coefficients r ht).alternant]
  rfl
end Family
end
end HeatKernel.ClassicalGroups
