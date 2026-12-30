/-
Cancellation of the wall polynomial with the conjugating density and the Jacobi determinant.
-/
import PolarHeat.StratumLogProduct
import PolarHeat.WallPolynomial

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

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

variable {ε : ℝ}

lemma poly_exp (h : StarFlow R G) (hx : ∀ i ∈ walls R q, 0 < -⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) :
    wallPoly R q x = exp (wallLog R q x + wallLog R q x) := by
  simp only [wallPoly,wallLog,← sum_add_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro i hi
  have he : log ⟪(R i).a,x⟫ = log (-⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) := by
    rw [← log_abs (-_ * _),abs_mul,abs_neg,mem_walls.mp hi,one_mul,log_abs]
  rw [← add_mul,add_halves,← mult_eq h,he,exp_nat_mul,exp_log (hx i hi)]

omit [FiniteDimensional ℝ V] in
lemma contracted_alive (e : Line R q d) (he : 0 < ε) (hl : ε < 1) :
    ∀ᶠ z in 𝓝 ((-ε) • q), ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ¬ inc (q+z) (R i).a := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : ⟪(R i).a,q⟫ = 0
  · simp [hi]
  have hn : ¬ inc (q + (-ε) • q) (R i).a := by
    rw [show q + (-ε) • q = (1-ε) • q by module]
    exact ClassicalType.Triple.active.sin
      ⟨abs_pos.mpr (by rw [real_inner_smul_right]; exact mul_ne_zero (sub_pos.mpr hl).ne' hi),
       e.interior (sub_pos.mpr hl) (sub_lt_self _ he) i⟩
  have hc : Continuous (fun z => sin (π * ⟪(R i).a,q+z⟫)) := by fun_prop
  exact (hc.continuousAt.eventually_ne hn).mono fun _ hz _ => hz

theorem weight_amp (h : StarFlow R G) (e : Line R q d) (he : 0 < ε) (hl : ε < 1) :
    ∀ᶠ z in 𝓝 ((-ε) • q), wallPoly R q z * exp (logWall R q z) * amp R (q+z) =
      exp (wallLog R q z) * exp (logProduct R q (q+z)) := by
  filter_upwards [wallPoly_near R q he,contracted_alive e he hl] with z hz hv
  rw [poly_exp h hz,mul_assoc,amp,← exp_add,log_identity e (fun i hi => Or.inl (hv i hi)),
    ← exp_add,← exp_add]
  congr 1
  ring
end
end PolarHeat.Stratum
