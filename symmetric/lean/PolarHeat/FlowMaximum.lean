/-
An ambient maximum principle for the inverse-time derivative.
The factor s^(d+2) makes a positive maximum impossible, including
at the endpoint of the time interval.
-/
import PolarHeat.Termwise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (L : Submodule ℤ V) [DiscreteTopology L] {s : ℝ} {v x : V}

lemma flow_trace (hs : 0 < s) (hv : ‖v‖ ≤ 1) (x : V) {ι : Type} [Fintype ι]
    (E : OrthonormalBasis ι ℝ V) :
    (∑ i, curvature L s v (E i) x) + 4 * s ^ 2 * changeRate L s v x =
      -(2 * (Fintype.card ι : ℝ) + 4) * s * flow L s v x := by
  have H (i) (_ : i ∈ (univ : Finset ι)) := sumC L hs hv (E.orthonormal.1 i).le x
  have h := (summable_sum H).tsum_add ((sumT L hs hv x).mul_left (4 * s ^ 2))
  unfold flow changeRate curvature
  rw [← Summable.tsum_finsetSum H, ← tsum_mul_left, ← h, ← tsum_mul_left]
  exact tsum_congr fun z => trace s v (x - z) E

def tilted (s : ℝ) (v x : V) := s ^ (Module.finrank ℝ V + 2) * flow L s v x

lemma tilted_eq (hs : 0 < s) (v x : V) :
    tilted L s v x = (s ^ (Module.finrank ℝ V + 1) / 2) * dtheta L s x v := by
  rw [tilted, flow_eq L hs, pow_succ s (Module.finrank ℝ V + 1)]
  ring

lemma no_peak (hs : 0 < s) (hv : ‖v‖ ≤ 1)
    (hm : IsLocalMax (tilted L s v) x)
    (ht : ∀ t, s ≤ t → tilted L t v x ≤ tilted L s v x) : tilted L s v x ≤ 0 := by
  let d := Module.finrank ℝ V
  let E := stdOrthonormalBasis ℝ V
  have hsp : ∀ u : V, ‖u‖ = 1 → curvature L s v u x ≤ 0 := by
    intro u hu
    have hc : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
      have h : Continuous (fun t : ℝ => x + t • u) := by fun_prop
      simpa using h.tendsto 0
    have hl : IsLocalMax (fun t : ℝ => flow L s v (x + t • u)) 0 := by
      have h := hc.eventually (show ∀ᶠ y in 𝓝 x, tilted L s v y ≤ tilted L s v x from hm)
      filter_upwards [h] with t h
      simp only [zero_smul, add_zero]
      exact le_of_mul_le_mul_left h (pow_pos hs _)
    exact second_nonpos ((eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)).mono
      (fun _ h => flow_first L hs hv hu.le x h)) (flow_second L hs hv hu.le x) hl
  have ht' : (d + 2 : ℝ) * flow L s v x + s * changeRate L s v x ≤ 0 := by
    have hd := ((hasDerivAt_id' s).pow (d+2)).mul (flow_time L hs hv x)
    have h := right_nonpos hd (by
      filter_upwards [self_mem_nhdsWithin] with t h
      exact ht _ (le_add_of_nonneg_right (show 0 < t from h).le))
    simp only [Pi.pow_apply] at h
    rw [mul_one, show d + 2 - 1 = d + 1 by omega, pow_succ s (d+1), Nat.cast_add] at h
    push_cast at h
    apply nonpos_of_mul_nonpos_right _ (pow_pos hs (d+1))
    linarith only [h]
  have hsum : (∑ i, curvature L s v (E i) x) ≤ 0 :=
    sum_nonpos fun i _ => hsp _ (E.orthonormal.1 i)
  have he := flow_trace L hs hv x E
  rw [Fintype.card_fin] at he
  by_contra! hpos
  have hp : 0 < flow L s v x := pos_of_mul_pos_right hpos (pow_pos hs _).le
  have hpos' : 0 < (2 * (d : ℝ) + 4) * s * flow L s v x := by positivity
  unfold d at *
  linarith only [he, hsum, hpos', mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 4 * s) ht']
end
end PolarHeat.Gaussian
