/-
Lipschitz continuity, scaling, translation and parity of the cone weights.
-/
import PolarHeat.ConeWeight

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

omit [InnerProductSpace ℝ V] in
lemma lip_mul {g : V → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun z => f z * g z) :=
  (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

omit [Fintype ι] in
lemma weight_lip (R : ι → Factor V) (q : V) (J : Finset ι) :
    LocallyLipschitz (weight R q J) := by
  classical
  have hc (a : V) : LocallyLipschitz (side q a) := by
    have hd : ContDiff ℝ 1 (fun z => ⟪a,z⟫) := (innerSL ℝ a).contDiff
    unfold side
    by_cases h : ⟪a,q⟫ = 0
    · simp only [if_pos h,abs_eq_max_neg]
      exact hd.locallyLipschitz.max hd.neg.locallyLipschitz
    simp only [if_neg h]
    exact (contDiff_const.mul hd).locallyLipschitz.max (.const 0)
  have hp (a : V) (n : ℕ) : LocallyLipschitz (fun x => side q a x ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using! LocallyLipschitz.const (α := V) (1:ℝ)
    | succ n ih =>
      simp only [pow_succ]
      exact lip_mul ih (hc a)
  unfold weight
  induction J using Finset.induction_on with
  | empty => simpa using! LocallyLipschitz.const (α := V) (1:ℝ)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact lip_mul (hp _ _) ih

lemma side_nonneg (q a x : V) : 0 ≤ side q a x := by
  unfold side
  split
  · exact abs_nonneg _
  exact le_max_right _ _

omit [Fintype ι] in
lemma weight_nonneg (R : ι → Factor V) (q : V) (J : Finset ι) (x : V) :
    0 ≤ weight R q J x :=
  prod_nonneg fun _ _ => pow_nonneg (side_nonneg ..) _

lemma side_scale (q a x : V) (ht : 0 ≤ t) :
    side q a (t • x) = t * side q a x := by
  simp only [side,real_inner_smul_right]
  split
  · rw [abs_mul,abs_of_nonneg ht]
  rw [mul_left_comm,mul_max_of_nonneg _ _ ht,mul_zero]

omit [Fintype ι] in
lemma weight_scale (R : ι → Factor V) (q : V) (J : Finset ι) (x : V) (ht : 0 ≤ t) :
    weight R q J (t • x) = t ^ height R J * weight R q J x := by
  simp only [weight,side_scale _ _ _ ht,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,height]

omit [Fintype ι] in
lemma weight_add (R : ι → Factor V) (q : V) (J : Finset ι)
    (hy : ∀ i ∈ J, ⟪(R i).a,y⟫ = 0) (x : V) :
    weight R q J (y+x) = weight R q J x := by
  apply prod_congr rfl
  intro i hi
  simp [side,inner_add_right,hy i hi]

lemma W_move (e : Line R q d) (s : ℝ) (x : V) :
    W R q (s • d+x) = W R q x :=
  weight_add _ _ _ (fun i hi => by
    rw [real_inner_smul_right,e.tangent i (mem_inc.mp hi),mul_zero]) x

lemma D0_neg (R : ι → Factor V) (q x : V) : D0 R q (-x) = D0 R q x := by
  apply prod_congr rfl
  intro i hi
  simp [side,mem_thru.mp hi]
end
end PolarHeat.Stratum
