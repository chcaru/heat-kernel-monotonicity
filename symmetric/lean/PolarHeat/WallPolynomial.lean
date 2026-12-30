/-
Polynomial realization of the period-wall factor in the interior of the cone.
-/
import PolarHeat.ContractedCenter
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

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ}

variable {ε b r : ℝ} {G : ℝ → V → ℝ}

def wallPoly (R : ι → Factor V) (q x : V) :=
  ∏ i ∈ walls R q, (-⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) ^ mult (R i)

lemma wallPoly_smooth (R : ι → Factor V) (q : V) : ContDiff ℝ ∞ (wallPoly R q) := by
  classical
  suffices ∀ S : Finset ι, ContDiff ℝ ∞ (fun x =>
      ∏ i ∈ S, (-⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) ^ mult (R i)) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact ((contDiff_const.mul (innerSL ℝ (R i).a).contDiff).pow _).mul ih

lemma wallPoly_near (R : ι → Factor V) (q : V) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 ((-ε) • q), ∀ i ∈ walls R q, 0 < -⟪(R i).a,q⟫ * ⟪(R i).a,x⟫ := by
  rw [eventually_all]
  intro i
  by_cases hi : i ∈ walls R q
  · have hh : -⟪(R i).a,q⟫ * ⟪(R i).a,(-ε) • q⟫ = ε := by
      rw [real_inner_smul_right]
      have hn := congrArg (fun t : ℝ => t^2) (mem_walls.mp hi)
      simp only [sq_abs,one_pow] at hn
      linear_combination ε * hn
    have hc : Continuous (fun x => -⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hh.symm ▸ he :
      0 < -⟪(R i).a,q⟫ * ⟪(R i).a,(-ε) • q⟫))] with z hz _
    exact hz
  exact Eventually.of_forall fun x hx => (hi hx).elim

lemma wallPoly_eq (R : ι → Factor V) (q : V) (he : 0 < ε) :
    weight R q (walls R q) =ᶠ[𝓝 ((-ε) • q)] wallPoly R q := by
  filter_upwards [wallPoly_near R q he] with x hx
  apply prod_congr rfl
  intro i hi
  have hh := hx i hi
  have hn : ⟪(R i).a,q⟫ ≠ 0 := by intro hz; simp [hz] at hh
  rw [side,if_neg hn,max_eq_left hh.le]

lemma spot_thru (R : ι → Factor V) (q d : V) (e : Line R q d) (ε s : ℝ) (y : V) :
    D0 R q (site q d ε (s,y)) = D0 R q y := by
  rw [shift_center]
  apply weight_add
  intro i hi
  have h := mem_thru.mp hi
  rw [center_eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    h,e.tangent i (inc_zero h),mul_zero,mul_zero,zero_add]
end
end PolarHeat.Stratum
