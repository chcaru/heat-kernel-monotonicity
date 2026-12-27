/-
Evaluation at every negative argument by changing the real exponential tilt.
-/
import FirstFoot.Wronskian
import FirstFoot.LaurentTilt

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

/-- The coefficient at label k multiplied by (−exp x)^k. -/
def atRadius (x : ℝ) (f : ℤ → ℝ) := twist (stretch x f)

def Evaluates (x : ℝ) (f : ℤ → ℝ) (u : ℝ) := HasSum (atRadius x f) u

namespace Evaluates

variable {x u v : ℝ} {f g : ℤ → ℝ}

theorem mul (hf : Evaluates x f u) (hg : Evaluates x g v) :
    Evaluates x (conv f g) (u*v) := by
  rw [Evaluates,atRadius,stretch_conv,twist_conv]
  exact conv_total hf hg

theorem scale (hf : Evaluates x f u) (c : ℝ) : Evaluates x (c • f) (c*u) := by
  refine (HasSum.mul_left c hf).congr_fun fun k => ?_
  simp only [atRadius,twist,stretch,Pi.smul_apply,smul_eq_mul]
  ring

theorem plus (hf : Evaluates x f u) (hg : Evaluates x g v) :
    Evaluates x (f+g) (u+v) := by
  refine (HasSum.add hf hg).congr_fun fun k => ?_
  simp only [atRadius,twist,stretch,Pi.add_apply,mul_add]

theorem minus (hf : Evaluates x f u) (hg : Evaluates x g v) :
    Evaluates x (f-g) (u-v) := by
  refine (HasSum.sub hf hg).congr_fun fun k => ?_
  simp only [atRadius,twist,stretch,Pi.sub_apply,mul_sub]

theorem unique (hf : Evaluates x f u) (hg : Evaluates x f v) : u = v :=
  HasSum.unique hf hg

end Evaluates

theorem atRadius_D (x : ℝ) (f : ℤ → ℝ) : atRadius x (D f) = D (atRadius x f) := by
  funext k
  unfold atRadius twist stretch D
  ring

variable {X : ℤ → ℝ} {n : ℕ} {T : ℝ}

theorem change_center (hr : OrderedLift n T X) (ht : 0 < T) (c y : ℝ) :
    Change (y-c) (hr.bits ht c) (hr.bits ht y) := by
  simpa using change_bits hr ht c (y-c)

theorem eval_bits (hr : OrderedLift n T X) (ht : 0 < T) (c y : ℝ) :
    ∃ v, Evaluates (y-c) (hr.bits ht c).mass v := by
  obtain ⟨a,_,he⟩ := change_center hr ht c y
  refine ⟨a*(hr.bits ht y).evenPart π,?_⟩
  rw [Evaluates,atRadius,he]
  refine ((sign_total _).mul_left a).congr_fun fun k => ?_
  simp only [twist,Pi.smul_apply,smul_eq_mul]
  ring

theorem eval_zero (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) (j : ℤ) :
    Evaluates (X j-c) (hr.bits ht c).mass 0 := by
  obtain ⟨a,_,he⟩ := change_center hr ht c (X j)
  have hs := (sign_total (hr.bits ht (X j))).mul_left a
  rw [bits_zero_at,mul_zero] at hs
  rw [Evaluates,atRadius,he]
  refine hs.congr_fun fun k => ?_
  simp only [twist,Pi.smul_apply,smul_eq_mul]
  ring

theorem eval_base (hr : OrderedLift n T X) (ht : 0 < T) (c y : ℝ) :
    ∃ u, 0 < u ∧ Evaluates (y-c) (base (hr.bits ht c)) u ∧
      Evaluates (y-c) (D (base (hr.bits ht c))) (u*(hr.bits ht y).mean) := by
  obtain ⟨a,ha,he⟩ := change_center hr ht c y
  have hp := hr.bits_zero ht c
  let u := (hr.bits ht c).mass 0
  have h : atRadius (y-c) (base (hr.bits ht c)) = (u⁻¹*a) • (hr.bits ht y).mass := by
    rw [atRadius,base,stretch_smul,← twist_stretch,he]
    have hs (r : ℝ) (f : ℤ → ℝ) : twist (r • f) = r • twist f := by
      funext k
      simp only [twist,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hs,twist_twice,smul_smul]
  refine ⟨u⁻¹*a,mul_pos (inv_pos.mpr hp) ha,?_,?_⟩
  · rw [Evaluates,h]
    have hz := (hr.bits ht y).probability.mul_left (u⁻¹*a)
    rw [mul_one] at hz
    exact hz
  rw [Evaluates,atRadius_D,h,D_scale]
  exact ((hr.bits ht y).integrable.hasSum.mul_left (u⁻¹*a))
end Laurent

end
end HeatKernel.FirstFoot
