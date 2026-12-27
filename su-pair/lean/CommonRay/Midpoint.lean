/-
Prove the lower exponential rate first in a small ball, and then
double its radius by convolution through a neighborhood of an
exact midpoint. Repetition reaches every pair in the group.
-/
import CommonRay.Growth
import CommonRay.Intrinsic

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open MetricHeat Geometric
open Radial (minimal normSq)
variable {d : ℕ} {B : Fin d → Mat n} {u : Vec n} {c : ℝ}

theorem cost_small (hu : cost (generator u) < π^2/4) (i : Fin n) : (u i)^2 < 1/16 := by
  rw [square_cost] at hu
  have h : (u i)^2 ≤ normSq u :=
    single_le_sum (f := fun j => (u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (2*π))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (hu.trans_eq (by ring))

theorem local_minimal (hz : ∑ i, u i = 0) (hu : cost (generator u) < π^2/4) :
    minimal ((2:ℝ) • u) := by
  refine Radial.minimal_of_range (c := 0) (sum_smul_zero hz _) fun j => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  constructor <;> nlinarith [cost_small hu j]

def Lower (h : Axes B) (R : ℝ) :=
  ∀ (a b : SU n), (h.space.dist a b)^2 < R → ∀ c, (h.space.dist a b)^2 < c →
    Tendsto (fun t => zoom c t * heat t a b) (𝓝[>] 0) atTop

theorem lower_ball (hn : 0 < n) (h : Axes B) : Lower h (π^2/4) := by
  intro a b hp c hc
  obtain ⟨u,hg,_,hd,_⟩ := intrinsic hn h a b
  rw [hd] at hp hc
  have hm := local_minimal hg.1 hp
  have he : (1/2:ℝ) • (2:ℝ) • u = u := by rw [smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul]
  exact local_lower (g := a⁻¹*b) hn hm (s := 1/2) (by norm_num) (by norm_num)
    (by rw [he]; exact hg) (by rw [he]; exact hc)

theorem lower_twice (hn : 0 < n) (h : Axes B) {R : ℝ} (hR : Lower h R) :
    Lower h (4*R) := by
  letI := h.space.toPseudoMetricSpace
  intro a b hab c hc
  obtain ⟨y,hya,hyb⟩ := midpoints hn h a b
  let U := {x : SU n | (h.space.dist a x)^2 < min R (c/4) ∧
    (h.space.dist x b)^2 < min R (c/4)}
  have ho : IsOpen U := by
    have h₁ : Continuous (fun x => (h.space.dist a x)^2) :=
      (continuous_const.dist continuous_id).pow _
    have h₂ : Continuous (fun x => (h.space.dist x b)^2) :=
      (continuous_id.dist continuous_const).pow _
    exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  have hy : y ∈ U := by
    dsimp only [U,Set.mem_setOf_eq]
    rw [hya,hyb]
    exact ⟨lt_min (by linarith) (by linarith),lt_min (by linarith) (by linarith)⟩
  exact propagate hn a b ho ⟨y,hy⟩
    (fun x hx => hR a x (lt_min_iff.mp hx.1).1 _ (lt_min_iff.mp hx.1).2)
    (fun x hx => hR x b (lt_min_iff.mp hx.2).1 _ (lt_min_iff.mp hx.2).2)

theorem lower_everywhere (hn : 0 < n) (h : Axes B) (k : ℕ) :
    Lower h (4^k * (π^2/4)) := by
  induction k with
  | zero => rw [pow_zero,one_mul]; exact lower_ball hn h
  | succ k ih => rw [pow_succ',mul_assoc]; exact lower_twice hn h ih

theorem lower_rate (hn : 0 < n) (h : Axes B) (a b : SU n) (hc : (h.space.dist a b)^2 < c) :
    Tendsto (fun t => zoom c t * heat t a b) (𝓝[>] 0) atTop := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((h.space.dist a b)^2/(π^2/4)) (by norm_num : (1:ℝ)<4)
  exact lower_everywhere hn h k a b ((div_lt_iff₀ (by positivity)).mp hk) _ hc

theorem upper_rate (hn : 0 < n) (h : Axes B) (a b : SU n) (hc : c < (h.space.dist a b)^2) :
    Tendsto (fun t => zoom c t * heat t a b) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hg,hm,hd,_⟩ := intrinsic hn h a b
  exact upper hn hg hm (hc.trans_eq hd)

end
end HeatKernel.FirstFoot.CommonRay
