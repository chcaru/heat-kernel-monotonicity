/-
The weighted divergence on the regular locus.
-/
import PolarHeat.WholeSlope
import PolarHeat.ConeGreen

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

def divergence (F : V → V) (x : V) :=
  ∑ i, let v := stdOrthonormalBasis ℝ V i
       deriv (fun s : ℝ => ⟪F (x+s • v),v⟫) 0

theorem weighted_div (hf : ContDiff ℝ 2 f) (w : V → ℝ) (b : V → ℝ)
    (h : ∀ v, HasDerivAt (fun s : ℝ => w (x+s • v)) (w x * b v) 0) :
    divergence (fun y => w y • gradV f y) x =
      w x * ∑ i, let v := stdOrthonormalBasis ℝ V i
                 second f x v v + b v * fderiv ℝ f x v := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  let v := stdOrthonormalBasis ℝ V i
  simp only [real_inner_smul_left,gradV_inner]
  rw [((h v).fun_mul (fixed_second hf x v v)).deriv]
  simp only [zero_smul,add_zero]
  ring

omit [FiniteDimensional ℝ V] in
lemma whole_pos (hx : Free R q x) : 0 < whole R q x :=
  prod_pos fun i hi => pow_pos (abs_pos.mpr (hx i hi)) _

theorem model_div (h : StarFlow R G) (hx : Free R q x) (hf : ContDiff ℝ 2 f) :
    rationalOp R q f x =
      (whole R q x)⁻¹ * divergence (fun y => whole R q y • gradV f y) x := by
  rw [weighted_div hf _ _ (whole_slope h hx),trace_rational,inv_mul_cancel_left₀ (whole_pos hx).ne']

end
end PolarHeat.Stratum
