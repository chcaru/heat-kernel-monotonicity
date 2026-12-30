/-
Directional derivative of the one-sided weight wherever all incident linear forms are nonzero.
-/
import PolarHeat.ConeHomogeneity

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

lemma side_variation (hx : ⟪a,x⟫ ≠ 0) (q v : V) :
    HasDerivAt (fun t : ℝ => side q a (x+t • v))
      (side q a x * (⟪a,v⟫ / ⟪a,x⟫)) 0 := by
  let c := ⟪a,v⟫ / ⟪a,x⟫
  have hd : HasDerivAt (fun t : ℝ => 1+t*c) c 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const c).const_add 1
  apply (hd.const_mul (side q a x)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (le_mem_nhds (show (0:ℝ) < 1+0*c from by simp))]
    with t ht
  rw [mul_comm (side _ _ _),← side_scale _ _ _ ht]
  have he : ⟪a,x+t • v⟫ = ⟪a,(1+t*c) • x⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp [c]
    field_simp
  unfold side
  rw [he]

lemma side_power (hx : ⟪a,x⟫ ≠ 0) (q v : V) (n : ℕ) :
    HasDerivAt (fun t : ℝ => side q a (x+t • v)^n)
      (side q a x^n * ((n:ℝ) * ⟪a,v⟫ / ⟪a,x⟫)) 0 := by
  cases n with
  | zero => simp; exact hasDerivAt_const _ _
  | succ n =>
    convert! (side_variation hx q v).pow (n+1) using 1
    rw [zero_smul,add_zero,Nat.add_sub_cancel,pow_succ]
    ring

variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

theorem W_deriv (h : StarFlow R G) (hx : Free R q x) (v : V) :
    HasDerivAt (fun t : ℝ => W R q (x+t • v))
      (W R q x * incidentSlope R q x v) 0 := by
  classical
  suffices ∀ J : Finset ι, J ⊆ incident R q →
      HasDerivAt (fun t : ℝ => weight R q J (x+t • v))
        (weight R q J x * ∑ i ∈ J, (R i).m * ⟪(R i).a,v⟫ / ⟪(R i).a,x⟫) 0 from
    this _ (Finset.Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty => simp [weight]; exact hasDerivAt_const _ _
  | @insert i J hi ih =>
    intro hj
    obtain ⟨hu,hv⟩ := insert_subset_iff.mp hj
    have hd := side_power (hx _ hu) q v (mult (R i))
    rw [mult_eq h] at hd
    simp only [weight,prod_insert hi,sum_insert hi]
    convert! hd.fun_mul (ih hv) using 1
    simp only [zero_smul,add_zero,weight]
    ring
end
end PolarHeat.Stratum
