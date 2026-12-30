/-
Carry the off-cut kernel expansion and its first derivative to moving coordinates.
-/
import PolarHeat.ContractedCenter
import PolarHeat.UniqueCoefficient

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

def profile (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) (b t : ℝ) (p : ℝ × V) :=
  G (b*t) (spot q d b p) * heatMass R G * reversePulse (exponent R) (b*t) (spot q d b p)

variable (j : InteriorAt R (b • q) G)

lemma interior_tail (hb : 0 < b) (d : V) : Tail
    (fun t p => b^2 * j.remainder (b*t) (spot q d b p)) := by
  have he := spot_start q d hb
  refine ⟨fun t ht => contDiff_const.mul
    (((j.continuous_remainder (mul_pos hb ht)).of_le (by decide)).comp
      ((spot_smooth ..).of_le (by decide))),
    ⟨_,(j.tail_value.comp he).const_mul _⟩,
    ⟨_,((j.tail_gradient (b • d) |>.comp he).const_mul (b^2)).congr' ?_⟩⟩
  filter_upwards [atStart_pos] with p hp
  have hd := (j.continuous_remainder (mul_pos hb hp)).differentiable (by norm_num)
  have hs := (spot_smooth q d b).differentiable (by simp)
  dsimp only [D,Function.comp_apply]
  erw [fderiv_const_mul ((hd _).comp p.2 (hs _)),fderiv_comp _ (hd _) (hs _),_root_.smul_apply,ContinuousLinearMap.comp_apply,
    spot_slope,smul_eq_mul]

theorem interior_series (hb : 0 < b) (d : V) :
    Series (profile R G q d b) (fun z => j.F 0 (spot q d b z))
      (fun z => b*j.poly.linear (spot q d b z)) := by
  refine ⟨j.smooth_zero.comp (spot_smooth ..),contDiff_const.mul
    (j.poly.first.comp (spot_smooth ..)),_,interior_tail j hb d,?_⟩
  filter_upwards [atStart_pos,tendsto_snd.eventually
    ((spot_limit q d b).eventually j.package.profile_eq)] with p hp h
  rw [profile,j.mass_eq,← h _ (mul_pos hb hp),j.decompose (mul_pos hb hp)]
  ring
end
end PolarHeat.Stratum
