/-
Concentration on the half period. Away from its center a reflected pair
decays exponentially in the power, even after multiplying by the power.
-/
import FirstFoot.CirclePowers
import FirstFoot.CircleComparison

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def pairP (T a : ℝ) (p : ℕ) (x : ℝ) := powers T p (x+a)+powers T p (x-a)
def pairD (T a : ℝ) (p : ℕ) (x : ℝ) := velocity T p (x+a)+velocity T p (x-a)

variable {T x a d : ℝ} {p : ℕ}

theorem pair_chain (ht : 0 < T) (a : ℝ) : Chain T (pairP T a) (pairD T a) := by
  constructor
  · intro p x
    rw [pairP,pairP, show -x+a = -(x-a) by ring, show -x-a = -(x+a) by ring,
      powers_even,powers_even, add_comm]
  · intro p x
    rw [pairP,pairP,show 2*T-x+a = 2*T-(x-a) by ring,show 2*T-x-a = 2*T-(x+a) by ring,
      powers_reflect, powers_reflect, add_comm]
  · intro p hp x
    have h1 := (powers_d ht hp (x+a)).comp x ((hasDerivAt_id' x).add_const a)
    have h2 := (powers_d ht hp (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
    rw [mul_one] at h1 h2
    exact h1.fun_add h2
  · intro p hp x
    have h1 := (powers_dd ht hp (x+a)).comp x ((hasDerivAt_id' x).add_const a)
    have h2 := (powers_dd ht hp (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
    rw [mul_one] at h1 h2
    have h := h1.fun_add h2
    rw [show nextOp p (pairP T a p x) (pairP T a (p+1) x) =
      nextOp p (powers T p (x+a)) (powers T (p+1) (x+a)) +
      nextOp p (powers T p (x-a)) (powers T (p+1) (x-a)) by unfold nextOp pairP; ring]
    exact h

theorem powers_pos (ht : 0 < T) (hp : 1 ≤ p) (x : ℝ) : 0 < powers T p x :=
  (pow_pos (pulse_pos _) p).trans_le
    ((sum_powers ht hp x).summable.le_tsum 0 fun _ _ => (pow_pos (pulse_pos _) _).le)

theorem pair_pos (ht : 0 < T) (hp : 1 ≤ p) (a x : ℝ) : 0 < pairP T a p x :=
  add_pos (powers_pos ht hp _) (powers_pos ht hp _)

theorem away (ht : 0 < T) (hx : d ≤ x) (hx' : x ≤ 2*T-d)
    (j : ℤ) : d ≤ |x+j*(2*T)| := by
  rcases le_or_gt 0 j with hj|hj
  · exact (hx.trans (le_add_of_nonneg_right (by positivity))).trans (le_abs_self _)
  · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hx', mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ 2*T)]

theorem powers_far (ht : 0 < T) (hd : 0 < d) (hx : d ≤ x) (hx' : x ≤ 2*T-d)
    (p : ℕ) : powers T (p+1) x ≤ pulse d ^ p * (2*K T 1 0) := by
  have h0 : K T 1 x ≤ K T 1 0 := by
    have ha := (compared ht).strict.antitoneOn
    rcases le_total x T with h | h
    · exact ha (left_mem_Icc.mpr ht.le) ⟨hd.le.trans hx,h⟩ (hd.le.trans hx)
    rw [← K_reflect T 1 x]
    exact ha (left_mem_Icc.mpr ht.le) ⟨by linarith,by linarith⟩ (by linarith)
  have hp := pulse_pos d
  refine le_trans (b := pulse d ^ p * (2*K T 1 x)) ?_ (by gcongr)
  refine hasSum_le ?_ (sum_powers ht (by omega : 1 ≤ p+1) x) ((sum_pulse ht x).mul_left _)
  intro j
  have hh : cosh d ≤ cosh (x+j*(2*T)) :=
    cosh_le_cosh.mpr (by rw [abs_of_pos hd]; exact away ht hx hx' j)
  have hk : pulse (x+j*(2*T)) ≤ pulse d := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (at_one.denom _) (add_le_add hh le_rfl)) (by norm_num)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pulse_pos _).le hk _) (pulse_pos _).le

theorem pair_far (ht : 0 < T) (hd : 0 < d) (hx : x ∈ Icc 0 T) (ha : a ∈ Icc 0 T)
    (hm : d ≤ |x-a|) (p : ℕ) :
    pairP T a (p+1) x ≤ pulse d ^ p * (4*K T 1 0) := by
  have hl := hx.1
  have hr := hx.2
  have hal := ha.1
  have har := ha.2
  have h1 : d ≤ x+a ∧ x+a ≤ 2*T-d := by
    rcases le_abs.mp hm with h|h <;> constructor <;> linarith
  have h2 : |x-a| ≤ 2*T-d := by
    have h : |x-a| ≤ T := abs_le.mpr (by constructor <;> linarith)
    linarith
  have he : powers T (p+1) (x-a) = powers T (p+1) |x-a| := by
    rcases le_total 0 (x-a) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,powers_even]
  rw [pairP,he]
  linarith only [powers_far ht hd h1.1 h1.2 p,powers_far ht hd hm h2 p]

theorem decay (hd : 0 < d) (C : ℝ) :
    Tendsto (fun p : ℕ => (↑(p+1:ℕ):ℝ) * (pulse d ^ p * C)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (pulse_pos d).le (pulse_lt hd)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (pulse_pos d).le (pulse_lt hd)
  have h := (h1.add h2).mul_const C
  rw [zero_add,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  push_cast
  ring

end
end HeatKernel.FirstFoot.Circle
