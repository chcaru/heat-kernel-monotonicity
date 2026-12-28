/-
Intrinsic matrix distance of each branch in the original time variable.
-/
import ClassicalGroups.AdLengths

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

variable {τ : ℝ}


def shiftTime (τ t : ℝ) := log t - log τ

theorem shift_zero (τ : ℝ) : shiftTime τ τ = 0 := sub_self _

theorem shift_limit (h : 0 < τ) : Tendsto (shiftTime τ) (𝓝 τ) (𝓝 0) := by
  simpa only [sub_self] using! ((continuousAt_log h.ne').tendsto.sub_const (log τ))

theorem time_shift (τ : ℝ) (ht : 0 < t) : time τ (shiftTime τ t) = t := by
  rw [time,shiftTime,add_sub_cancel,exp_log ht]

theorem side_shift (h : 0 < τ) (ht : 0 < t) :
    (shiftTime τ t < 0 ↔ t < τ) ∧ (0 < shiftTime τ t ↔ τ < t) := by
  rw [shiftTime,sub_neg,sub_pos,log_lt_log_iff ht h,log_lt_log_iff h ht]
  trivial

def stretchTime (a : Bool) (τ t : ℝ) :=
  if a then √(dslope log τ t) else dslope log τ t

theorem stretch_pos (a : Bool) (h : 0 < τ) : 0 < stretchTime a τ τ := by
  rw [stretchTime,dslope_same,deriv_log]
  split <;> positivity

theorem stretch_cont (a : Bool) (h : 0 < τ) : ContinuousAt (stretchTime a τ) τ := by
  have hd := continuousAt_dslope_same.mpr (hasDerivAt_log h.ne').differentiableAt
  cases a
  · exact hd
  exact hd.sqrt

theorem target_time (a : Bool) (h : 0 < τ) :
    ∀ᶠ t in 𝓝 τ,
    |target a (shiftTime τ t)| = |target a (t-τ)| * stretchTime a τ t := by
  filter_upwards [(stretch_cont false h).eventually (lt_mem_nhds (stretch_pos false h))] with t ht
  change 0 < dslope log τ t at ht
  have he : shiftTime τ t = (t-τ)*dslope log τ t := (sub_smul_dslope log τ t).symm
  cases a
  · simp [target,he,abs_mul,abs_of_pos ht,stretchTime]
  simp [target,he,← neg_mul,Real.sqrt_mul' _ ht.le,stretchTime]


def PowerLaw (b : Fin n) (L : Law F S) (τ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ∃ C > 0, Tendsto f (𝓝 τ) (𝓝 C) ∧
    ∀ᶠ t in 𝓝 τ, ∀ X, ∀ hx : X ∈ sheet L (shiftTime τ t),
      MatrixHeat.distance (scalar b 1) (patch b X (sheet_tangent L hx)) =
        (if 2*S.card = n then √(τ-t) else |t-τ|) * f t

theorem power (b : Fin n) (L : Law F S) (h : 0 < τ) : PowerLaw b L τ := by
  obtain ⟨f,C,hC,hf,he⟩ := sheet_power L
  let a := balanced S
  refine ⟨fun t => stretchTime a τ t * f (shiftTime τ t),_,mul_pos (stretch_pos a h) hC,
    (stretch_cont a h).tendsto.mul (hf.comp (shift_limit h)),?_⟩
  filter_upwards [(shift_limit h).eventually (sheet_small L (short n)),
    (shift_limit h).eventually he,target_time a h] with t hm hh ht
  intro X hx
  rw [distance_patch _ _ (hm X hx (sheet_tangent L hx)),hh _ hx,ht,mul_assoc]
  have he : |target a (t-τ)| = (if 2*S.card = n then √(τ-t) else |t-τ|) := by
    by_cases he' : 2*S.card = n <;> simp [a,target,balanced,he']
  rw [he]

theorem active_shift (h : 0 < τ) (ht : 0 < t) (S : Finset (Fin n)) :
    active (balanced S) (shiftTime τ t) ↔ t < τ ∨ (2*S.card ≠ n ∧ τ < t) := by
  rw [active,(side_shift h ht).1,(side_shift h ht).2]
  simp [balanced]
end
end HeatKernel.FirstFoot.Branches
