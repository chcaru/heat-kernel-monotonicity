/-
The specialized Cauchy identity from the box balance, proved without a character decomposition.
-/
import ClassicalGroups.LevelBalance

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem W_eq (hn : 0 < n) (d : ℕ) :
    W n d = (↑((d+(n^2-1)).choose (n^2-1)):ℝ) := by
  let k := n^2-1
  have he : k+1 = n^2 := Nat.sub_add_cancel (show 0 < n^2 by positivity)
  induction d with
  | zero => simp [weight_zero]
  | succ d ih =>
    have h := induct n d
    rw [ih] at h
    change ((n:ℝ)^2 + d)*((d+k).choose k:ℝ) = _ at h
    have eq := Nat.choose_mul_succ_eq (d+k) k
    rw [show d+k+1-k=d+1 by omega,show d+k+1=d+1+k by omega] at eq
    have hx := congrArg ((↑):ℕ → ℝ) eq
    push_cast at hx
    have h' : (k:ℝ)+1=(n:ℝ)^2 := by exact_mod_cast he
    change _ = ((d+1+k).choose k:ℝ)
    apply mul_left_cancel₀ (by positivity : (d:ℝ)+1 ≠ 0)
    rw [← h,← h']
    linarith

abbrev Diagram (n : ℕ) := ℕ × (Fin n → ℤ)

def activity (x : ℝ) (v : Diagram n) := x ^ v.1 * gate v.1 (fun m => size m ^ 2) v.2

theorem active {x : ℝ} (hx : 0 ≤ x) (v : Diagram n) : 0 ≤ activity x v := by
  unfold activity gate;split <;> positivity

theorem cauchy (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasSum (activity (n := n) x) (1/(1-x)^(n^2)) := by
  have hw : HasSum (fun d => x^d * W n d) (1/(1-x)^(n^2)) := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one (n^2-1)
      (by simpa [norm_of_nonneg hx] using hu : ‖x‖ < 1)
    rw [Nat.sub_add_cancel (by positivity : 0 < n^2)] at h
    exact h.congr_fun fun d => by rw [W_eq hn,mul_comm]
  have hl (d : ℕ) : HasSum (fun m => activity (n := n) x (d,m)) (x^d * W n d) :=
    (sum_gate d (fun m : Fin n → ℤ => size m ^ 2)).hasSum.mul_left _
  have hs : Summable (activity (n := n) x) :=
    (summable_prod_of_nonneg (fun v => active hx v)).mpr
      ⟨fun d => (hl d).summable,hw.summable.congr fun d => (hl d).tsum_eq.symm⟩
  rw [← hw.tsum_eq,← show (fun d => ∑' m, activity (n := n) x (d,m)) =
    (fun d => x^d*W n d) from funext fun d => (hl d).tsum_eq,← hs.tsum_prod]
  exact hs.hasSum
end
end HeatKernel.FirstFoot.LateTime
