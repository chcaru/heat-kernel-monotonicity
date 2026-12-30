/-
The spatial Jacobian balances the remaining power of time and gives the even weighted Gaussian.
-/
import PolarHeat.ContractedIntegrand
import PolarHeat.LocalAverage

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

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

omit [FiniteDimensional ℝ V] in
lemma D0_scale (R : ι → Factor V) (q : V) {w : ℝ} (hw : 0 ≤ w) (z : V) :
    (√w)^(finrank ℝ V) * D0 R q (√w • z) = w^(depth R q) * D0 R q z := by
  rw [D0,weight_scale R q _ z (sqrt_nonneg _),← mul_assoc,← pow_add,← rpow_natCast,
    ← rpow_div_two_eq_sqrt _ hw,depth]
  push_cast
  rfl

include j in
lemma main_scale (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (s : ℝ) (z : V) :
    let w := ε*(1-ε)*t
    (√w)^(finrank ℝ V) * m.mainTerm t (ε*t) s (center q d ε s + √w • z) =
      constant R G q ε * density R q z * m.localPart ε t (s,√w • z) := by
  set w := ε*(1-ε)*t
  have hb := sub_pos.mpr hl
  have hw : 0 < w := by unfold w; positivity
  have hp := mass_positive j
  have hd := m.main_site he hl ht s (√w • z)
  have hi : exp (-(‖√w • z‖^2)/(4*w)) = bell z := by
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hw.le,bell]
    congr 1
    field_simp
  rw [hi] at hd
  dsimp only
  rw [← shift_center]
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc,mul_comm (heatMass R G),mul_assoc,hd]
  change _ = heatMass R G * (constant R G q ε * (D0 R q z * bell z) * _)
  rw [constant]
  calc
    _ = ((√w)^(finrank ℝ V) * D0 R q (√w • z)) *
        prefactor R q ε * t^(-depth R q) * bell z * m.localPart ε t (s,√w • z) := by ring
    _ = _ := by
      rw [D0_scale R q hw.le,show w = ε*(1-ε)*t from rfl,
        mul_rpow (by positivity : 0 ≤ ε*(1-ε)) ht.le,rpow_neg ht.le]
      field_simp
end LocalData
end
end PolarHeat.Stratum
