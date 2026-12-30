/-
Paired Taylor expansion with a uniform fourth-order bound on a normed space.
-/
import PolarHeat.FourSteps
import PolarHeat.DirectionalBounds

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → F} {x v : E}

variable {g : E → ℝ}

lemma chain_along (h : ContDiff ℝ ∞ g) (x v : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => chain v g n (x+s • v)) (chain v g (n+1) (x+t • v)) t := by
  have he : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa using! ((hasDerivAt_id' t).smul_const v).const_add x
  exact ((chain_smooth h v n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t he

lemma chain_reverse (h : ContDiff ℝ ∞ g) (x v : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => chain v g n (x-s • v)) (-chain v g (n+1) (x-t • v)) t := by
  simpa [Function.comp_def,sub_eq_add_neg] using!
    (chain_along h x v n (-t)).comp t (hasDerivAt_id' t).neg

theorem symmetric_bound (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x v, |g (x+v) + g (x-v) - 2*g x - D v (D v g) x| ≤ C * ‖v‖^4 := by
  obtain ⟨C,hC,hb⟩ := chain_bound 4 h k
  refine ⟨2*C,by positivity,fun x v => ?_⟩
  have hp (n : ℕ) (t : ℝ) :=
    (chain_along h x v n t).fun_add (chain_reverse h x v n t)
  have hm (n : ℕ) (t : ℝ) :
      HasDerivAt (fun r : ℝ => chain v g n (x+r • v) + -chain v g n (x-r • v))
        (chain v g (n+1) (x+t • v) + chain v g (n+1) (x-t • v)) t := by
    simpa only [neg_neg] using! (chain_along h x v n t).fun_add (chain_reverse h x v n t).neg
  have hh := four_steps (C := 2*C*‖v‖^4) (by positivity) (hp 0) (hm 1) (hp 2) (hm 3)
    (fun t => by
      refine (abs_add_le ..).trans ?_
      rw [← Real.norm_eq_abs,← Real.norm_eq_abs,two_mul,add_mul]
      exact add_le_add (hb v _) (hb v _))
  simp only [zero_smul,one_smul,add_zero,sub_zero,add_neg_cancel] at hh
  change |(g (x+v) + g (x-v)) - (g x + g x) -
    (D v (D v g) x + D v (D v g) x)/2 - 0/6| ≤ _ at hh
  rw [← two_mul,← two_mul,mul_div_cancel_left₀ _ two_ne_zero,zero_div,sub_zero] at hh
  exact hh
end
end PolarHeat.Stratum
