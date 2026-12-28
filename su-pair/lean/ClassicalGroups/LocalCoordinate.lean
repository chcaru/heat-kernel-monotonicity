/-
A positive change of amplitude and the signs of the radial Hessian on the nontrivial branches.
-/
import ClassicalGroups.RemoveTwice

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

namespace Model

variable {a : Bool} {f : Plane → ℝ} (M : Model f a)

def L (s r : ℝ) := r * M.v (s,r)

def rate (p : Plane) := M.v p + p.2 * D baseR M.v p

theorem rate_pos : ∀ᶠ p in 𝓝 (0:Plane), 0 < M.rate p := by
  have hc : ContinuousAt M.rate 0 := M.dv.continuousAt.add
    (continuous_snd.continuousAt.mul ((M.dv.continuousAt_fderiv (by simp)).clm_apply continuousAt_const))
  exact hc.eventually (lt_mem_nhds (by simpa [rate] using M.hv))

theorem derivative {g : Plane → ℝ} {s r : ℝ} (hg : DifferentiableAt ℝ g (s,r)) :
    HasDerivAt (fun x => g (s,x)) (D baseR g (s,r)) r := by
  exact hg.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))

theorem dL {s r : ℝ} (hv : DifferentiableAt ℝ M.v (s,r)) :
    HasDerivAt (M.L s) (M.rate (s,r)) r := by
  simpa only [one_mul] using! (hasDerivAt_id' r).mul (derivative hv)

theorem local_diff {g : Plane → ℝ} (h : ContDiffAt ℝ ∞ g 0) :
    ∀ᶠ p in 𝓝 (0:Plane), DifferentiableAt ℝ g p :=
  ((h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
    fun _ he => he.differentiableAt one_ne_zero

def sign (a : Bool) (r y : ℝ) : Prop := if a then r*y < 0 else 0 < y

def Good (p : Plane) : Prop :=
  0 < M.u p ∧ 0 < M.v p ∧ 0 < M.rate p ∧
  HasDerivAt (M.L p.1) (M.rate p) p.2 ∧
  (f p = 0 ↔ shape a (M.L p.1 p.2) = p.1) ∧
  (f p = 0 → p.2 ≠ 0 → sign a p.2 (deriv (fun x => f (p.1,x)) p.2))

theorem good : ∀ᶠ p in 𝓝 (0:Plane), M.Good p := by
  filter_upwards [M.du.continuousAt.eventually (lt_mem_nhds M.hu),
    M.dv.continuousAt.eventually (lt_mem_nhds M.hv), M.rate_pos,local_diff M.du,local_diff M.dv,
    eventually_eventually_nhds.mpr M.eq] with p hu hv hr du dv he
  obtain ⟨s,r⟩ := p
  have hd := M.dL dv
  have iff0 : f (s,r) = 0 ↔ shape a (M.L s r) = s := by
    rw [he.self_of_nhds,mul_eq_zero,or_iff_right hu.ne',sub_eq_zero]
    rfl
  refine ⟨hu,hv,hr,hd,iff0,?_⟩
  intro h hn
  have ee : (fun x => f (s,x)) =ᶠ[𝓝 r] fun x => M.u (s,x) * (shape a (M.L s x) - s) :=
    (show Continuous (fun x => (s,x)) by fun_prop).continuousAt.eventually he
  have he' := iff0.mp h
  have hd' := derivative du
  cases a
  · simp only [sign,shape,Bool.false_eq_true,if_false] at he' ee ⊢
    rw [((hd'.mul (hd.sub_const s)).congr_of_eventuallyEq ee).deriv,he',sub_self,mul_zero,zero_add]
    exact mul_pos hu hr
  simp only [sign,shape,if_true] at he' ee ⊢
  rw [((hd'.mul ((hd.pow 2).neg.sub_const s)).congr_of_eventuallyEq ee).deriv]
  simp only [Pi.neg_apply,Pi.pow_apply,he',sub_self,mul_zero,zero_add,Nat.cast_ofNat,show 2-1 = 1 by rfl,
    pow_one]
  unfold L
  change r ≠ 0 at hn
  have hh := mul_pos (sq_pos_of_ne_zero hn) (mul_pos hu (mul_pos hv hr))
  linarith

end Model
end
end HeatKernel.FirstFoot.Branches
