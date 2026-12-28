/-
Derivative of the two extreme modes along an arbitrary admissible diagonal line.
-/
import ClassicalGroups.TraceSeries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def cosineTrace (u : Vec n) := ∑ i, cos (2*π*u i)
def rise (u v : Vec n) := ∑ i, -sin (2*π*u i)*(2*π*v i)

theorem trace_re (e : ℤ) (he : e = 1 ∨ e = -1) (u : Vec n) :
    (tone e u).re = cosineTrace u := by
  rw [tone,Complex.re_sum,cosineTrace]
  refine sum_congr rfl fun i _ => ?_
  rw [Weyl.oscillation,Weyl.freq,Complex.exp_re]
  rcases he with rfl|rfl <;> simp

theorem trace_deriv (u v : Vec n) :
    HasDerivAt (fun s => cosineTrace (mix u v s)) (rise u v) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have hd := ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (u i)).const_mul (2*π)).cos
  simpa only [one_mul,zero_mul,add_zero] using! hd

theorem inside_simple (hn : 3 ≤ n) (h : Pair u v) (ht : 0 < t)
    (hk : k = 1 ∨ k = n-1) {l : Label n} (hl : l ∈ packet (by omega : 0 < n) k) :
    simple t u v l = fun s => n*cosineTrace (mix u v s)*exp (-t*first n) := by
  have he : direction k = 1 ∨ direction k = -1 := by unfold direction;split <;> simp
  funext s
  rw [simple,inside hn (balanced h.start h.velocity s) ht hk hl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,mul_zero,sub_zero,trace_re _ he]

def low (hn : 0 < n) := packet hn 1 ∪ packet hn (n-1)

theorem low_size (hn : 3 ≤ n) :
    #(low (by omega : 0 < n)) = n.factorial+n.factorial := by
  rw [low,card_union_of_disjoint (separate hn),packet_card,packet_card]

theorem low_velocity (hn : 3 ≤ n) (h : Pair u v) (ht : 0 < t)
    {l : Label n} (hl : l ∈ low (by omega : 0 < n)) :
    exp (t*first n)*velocity t u v l = n*rise u v := by
  have he : simple t u v l = fun s => n*cosineTrace (mix u v s)*exp (-t*first n) := by
    rcases mem_union.mp hl with hl|hr
    · exact inside_simple hn h ht (.inl rfl) hl
    exact inside_simple hn h ht (.inr rfl) hr
  rw [velocity,he,(((trace_deriv u v).const_mul (n:ℝ)).mul_const _).deriv,
    mul_left_comm,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]

theorem above_low (hn : 3 ≤ n) (h : Pair u v) (ht : 0 < t)
    {l : Label n} (hl : l ∉ low (by omega : 0 < n)) (he : casimir l.val ≤ first n) :
    velocity t u v l = 0 := by
  rw [low,mem_union,not_or] at hl
  obtain ⟨a,ha⟩ := outside hn hl.1 hl.2 he
  have hc : simple t u v l = fun _ => a.re := by
    funext s
    rw [simple,ha _ (balanced h.start h.velocity s) _ ht]
  rw [velocity,hc,deriv_const]
end
end HeatKernel.FirstFoot.Spectral
