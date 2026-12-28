/-
Dominated convergence for the finite Bernoulli convolutions throughout the punctured plane.
-/
import ClassicalGroups.Annulus
import FirstFoot.SampleTwist

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open IntegerLaw

variable {f : ℕ → IntegerLaw} {q : IntegerLaw}

def value (p : IntegerLaw) (z : ℂ) := Contour.series 0 p.mass z

theorem bound_mass {p q : IntegerLaw} {C : ℝ} (h : ∀ i, p.mass i ≤ C * q.mass i)
    (x : ℝ) (i : ℤ) : |stretch x p.mass i| ≤ C * |stretch x q.mass i| := by
  rw [stretch,stretch,abs_of_nonneg (mul_nonneg (exp_pos _).le (p.positive _)),
    abs_of_nonneg (mul_nonneg (exp_pos _).le (q.positive _)),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h i) (exp_pos _).le

theorem partial_rapid (h : Converges f q) (hr : Rapid q.mass) (k : ℕ) :
    Rapid (f k).mass := by
  obtain ⟨C,_,hh⟩ := h.bound
  intro x
  exact ((hr x).abs.mul_left C).of_norm_bounded fun i => (norm_eq_abs _).trans_le
    (bound_mass (hh k) x i)

theorem value_limit (h : Converges f q) (hr : Rapid q.mass) (z : ℂ) :
    Tendsto (fun k => value (f k) z) atTop (𝓝 (value q z)) := by
  obtain ⟨C,_,hh⟩ := h.bound
  exact tendsto_tsum_of_dominated_convergence (((hr (z.re-0)).abs).mul_left C)
    (f := fun k i => Contour.term 0 (f k).mass i z)
    (g := fun i => Contour.term 0 q.mass i z)
    (fun i => (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (h.entries i)).mul_const _) (Eventually.of_forall fun k i =>
      (term_norm z i).trans_le (bound_mass (hh k) _ _))

theorem finite_rapid (p : IntegerLaw) (k : ℤ)
    (hp : ∀ i, i ≠ 0 → i ≠ k → p.mass i = 0) : Rapid p.mass := by
  intro x
  refine summable_of_ne_finset_zero (s := {0,k}) fun i hi => ?_
  simp only [mem_insert,mem_singleton,not_or] at hi
  rw [stretch,hp i hi.1 hi.2,mul_zero]

theorem value_bernoulli {a : ℝ} (ha : 0 < a) (z : ℂ) :
    value (bern ha) z = (1 + (a:ℂ) * Complex.exp z)/(1+a) := by
  rw [value,Contour.series,tsum_eq_sum (s := {0,1})]
  · simp [Contour.term,bern,bit]
    ring
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [Contour.term,bern,bit,hi.1,hi.2]

theorem value_reverse (p : IntegerLaw) (z : ℂ) : value p.flip z = value p (-z) := by
  unfold value Contour.series
  rw [← (Equiv.neg ℤ).tsum_eq (fun i => Contour.term 0 p.flip.mass i z)]
  exact tsum_congr fun i => by simp [Contour.term,IntegerLaw.flip]


def oneBit (w : ℂ) (a : ℝ) : ℂ := (1+(a:ℂ)*w)/(1+a)

def twoBits (w : ℂ) (a : ℝ) : ℂ := (1+(a:ℂ)*w)*(1+(a:ℂ)*w⁻¹)/(1+(a:ℂ))^2

theorem pair_eval {a : ℝ} (ha : 0 < a) (z : ℂ) :
    value ((bern ha).plus (bern ha).flip) z = twoBits (Complex.exp z) a := by
  have hp := finite_rapid (bern ha) 1 (by intro i hi he; simp [bern,bit,hi,he])
  have hq := finite_rapid (bern ha).flip (-1) (by
    intro i hi he
    simp [bern,IntegerLaw.flip,bit,hi,show -i ≠ 1 by omega])
  change Contour.series 0 (conv _ _) z = _
  rw [series_mul hp hq]
  change value (bern ha) z * value (bern ha).flip z = _
  rw [value_reverse,value_bernoulli,value_bernoulli,Complex.exp_neg,twoBits,div_mul_div_comm,sq]

theorem pair_rapid (V : ℤ → ℝ) (j : ℕ) : Rapid (RayCount.pair V 0 j).mass := by
  exact rapid_conv
    (finite_rapid (bern (exp_pos (rightArg V 0 j))) 1
      (by intro i hi he; simp [bern,bit,hi,he]))
    (finite_rapid (bern (exp_pos (leftArg V 0 j))).flip (-1) (by
      intro i hi he
      simp [bern,IntegerLaw.flip,bit,hi,show -i ≠ 1 by omega]))

theorem finite_product (R : Row n T) (z : ℂ) (N : ℕ) :
    value (RayCount.trunc R.labels 0 N) z =
      ∏ i ∈ range N, twoBits (Complex.exp z) (R.α i) := by
  induction N with
  | zero =>
    rw [value,Contour.series,tsum_eq_single 0]
    · simp [Contour.term,RayCount.trunc,partialLaw,point]
    intro i hi
    simp [Contour.term,RayCount.trunc,partialLaw,point,hi]
  | succ N ih =>
    have hr := partial_rapid (R.tails.active 0).conv (law_rapid R.tails 0) N
    rw [prod_range_succ,← ih]
    refine (series_mul hr (pair_rapid _ _) _ _).trans ?_
    change _ * value (RayCount.pair R.labels 0 N) z = _
    rw [R.pair_id,pair_eval]
    rfl
end
end HeatKernel.FirstFoot.Winding
