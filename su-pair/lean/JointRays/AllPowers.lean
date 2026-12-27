/-
The normalization is the difference of the first spectral power
and its value for twice that eigenvalue. This vanishes linearly at
order zero and has the exact exponential rate at infinity.
-/
import JointRays.Normalize
import JointRays.Simultaneous

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {β : ℝ}

theorem compare_mass (hn : 2 ≤ n) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → c * multiplier n β ≤ factorMass n b β := by
  let g := CommonRay.gap n
  let m := fast n 2/2
  have hg : 0 < g := gap_pos hn
  have hm : 0 < m := half_pos (exp_pos _)
  refine ⟨m/(g+m),by positivity,fun β hβ => ?_⟩
  have hΓ := Gamma_pos_of_pos hβ
  have hh := mul_le_mul_of_nonneg_left (normalized hn hb hβ) hm.le
  have hi := mul_le_mul_of_nonneg_left (minimum_mass hn hb hβ) hg.le
  rw [factorMass,← div_eq_inv_mul,le_div_iff₀ hΓ,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (add_pos hg hm)]
  change m * (multiplier n β * Gamma β) ≤ m * (g + mass n b (powerLaw β)) at hh
  change g*m ≤ g*mass n b (powerLaw β) at hi
  linarith

theorem reweight {ι : Type} {F : ι → SU (d+2) → ℝ} {w v : ι → ℝ}
    (hf : Terminal d F w) (hc : 0 < C) (hv : ∀ i, C * v i ≤ w i) :
    Terminal d F v := by
  obtain ⟨m,hm,B,hB,hh⟩ := hf
  refine ⟨m*C,mul_pos hm hc,B,hB,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with y hy hp
  refine ⟨hy.1,hy.2.1,fun i r hr => le_trans ?_ (hy.2.2 i r hr)⟩
  rw [mul_right_comm m C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv i) (mul_pos hm (sub_pos.mpr (Set.mem_Iio.mp hp))).le

theorem normalized_strip (hd : 2 ≤ d) :
    Terminal d (fun i : Set.Ioi (0:ℝ) => potential i.val) (fun i => multiplier (d+2) i.val) := by
  obtain ⟨b,hb,he⟩ := positive_strip hd
  obtain ⟨c,hc,hh⟩ := compare_mass (show 2 ≤ d+2 by omega) hb
  exact reweight he hc (fun i => hh _ i.property)

theorem normalized_arc (hn : 4 ≤ n) {B : Fin d → Mat n} (h : Axes B) :
    Together h (fun i : Set.Ioi (0:ℝ) => potential i.val) (fun i => multiplier n i.val) := by
  generalize he : n = k at *
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact simultaneous h (normalized_strip (by omega)) (fun i => multiplier_pos (by omega) i.property)

end
end HeatKernel.FirstFoot.JointRays
