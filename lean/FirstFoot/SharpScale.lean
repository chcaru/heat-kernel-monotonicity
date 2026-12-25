/-
Keep the first exponentially small term, including its polynomial prefactor.
-/
import FirstFoot.SlopeLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Sampling Terminal

def scale (c : ℝ) (d : ℕ) (t : ℝ) := exp (c*t)*(t⁻¹)^d

/-- f(t) = a + (b + o(1)) t^d exp(-ct), for c > 0. -/
def Next (c : ℝ) (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun t => scale c d t * (f t - a)) atTop (𝓝 b)

namespace Next

variable {c a b u v : ℝ} {d : ℕ} {f g : ℝ → ℝ}

theorem limit (h : Next c d f a b) (hc : 0 < c) : Tendsto f atTop (𝓝 a) := by
  have hv := ((Fast.rate hc d).mul_const (exp (-c))).mul h
  simp only [zero_mul] at hv
  have hh := hv.add_const a
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [scale]
  rw [mul_assoc (t^d),← exp_add,← mul_assoc _ _ (f t-a),← mul_assoc _ _ ((t⁻¹)^d),
    mul_assoc (t^d) _ (exp _),← exp_add,show -(t-1)*c + -c + c*t = 0 by ring,
    exp_zero,mul_one,← mul_pow,mul_inv_cancel₀ ht.ne',one_pow,one_mul,sub_add_cancel]

theorem const (c : ℝ) (d : ℕ) (a : ℝ) : Next c d (fun _ => a) a 0 := by
  simp only [Next,sub_self,mul_zero,tendsto_const_nhds]

theorem smul (h : Next c d f a b) (z : ℝ) :
    Next c d (fun t => z*f t) (z*a) (z*b) :=
  (h.const_mul z).congr fun _ => by ring

theorem add (h : Next c d f a b) (k : Next c d g u v) :
    Next c d (fun t => f t + g t) (a+u) (b+v) :=
  (Tendsto.add h k).congr fun _ => by ring

theorem mul (h : Next c d f a b) (k : Next c d g u v) (hc : 0 < c) :
    Next c d (fun t => f t * g t) (a*u) (b*u+a*v) :=
  ((Tendsto.mul h (k.limit hc)).add (Tendsto.const_mul a k)).congr fun _ => by ring

theorem up (h : Next c d f a b) : Next c (d+1) f a 0 := by
  have hh := Tendsto.mul h tendsto_inv_atTop_zero
  rw [mul_zero] at hh
  exact hh.congr fun _ => by unfold scale; rw [pow_succ]; ring

theorem times (h : Next c d f a b) : Next c (d+1) (fun t => t*(f t-a)) 0 b := by
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [sub_zero,scale,pow_succ]
  field_simp

theorem slower (h : Next c d f a b) (hu : u < c) : Next u d f a 0 := by
  have hh := Tendsto.mul h ((tendsto_exp_neg_atTop_nhds_zero).comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hu)))
  rw [mul_zero] at hh
  refine hh.congr fun t => ?_
  simp only [scale,Function.comp_apply,id_eq,show u*t = c*t + -((c-u)*t) by ring,exp_add]
  ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A B : ι → ℝ}
    (h : ∀ i, Next c d (F i) (A i) (B i)) :
    Next c d (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  unfold Next
  simp only [← sum_sub_distrib,mul_sum]
  exact tendsto_finsetSum s fun i _ => h i

end Next

end Sharp

end
end HeatKernel.FirstFoot
