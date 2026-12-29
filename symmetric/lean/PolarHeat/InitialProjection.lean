/-
Identify the coefficient of every radial eigenfunction using concentration at the pole.
-/
import PolarHeat.PoleConcentration

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}
namespace Average

variable (b : Average L μ K) [IsProbabilityMeasure μ]


variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ} {n : ι → ℕ} {e : ℝ}
include b

theorem coefficient (p : RadialLaw L R D) (hn : Natural R n) (hf : Test L R e f)
    (a : ∀ t, 0 < t → ∀ x, 0 < D.profile t x) (h : Concentrates L D.profile) :
    (∫ x,jac R n x * f x * D.layer (rate e) x ∂μ) =
      f 0 * ∫ x,jac R n x * D.layer 0 x ∂μ := by
  let M := ∫ x,jac R n x * D.layer 0 x ∂μ
  let Z := ∫ x,jac R n x * f x * D.layer (rate e) x ∂μ
  have hp : 0 < M := b.mass_pos p hn (a _ one_pos)
  have hy : Tendsto (fun t => |Z*exp (-(rate e)*t) - f 0*M|) (𝓝[>] (0:ℝ))
      (𝓝 |Z - f 0*M|) := by
    have hc : Continuous (fun t => |Z*exp (-(rate e)*t) - f 0*M|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _)
  intro ε hε
  let δ := ε / (1+M)
  have hd : 0 < δ := by unfold δ;positivity
  have hw := (jac_limited R n).1
  apply le_of_tendsto hy
  filter_upwards [concentrate_test h a hf.2.1.continuous hf.1 hw (jac_nonneg R n) b.compact hd,
    self_mem_nhdsWithin] with t ht ht₀
  have h₁ := (D.spatial ht₀).continuous
  have ha := b.integrable (show Continuous (fun x => jac R n x * f x * D.profile t x)
      from (hw.mul hf.2.1.continuous).mul h₁)
  have hb := b.integrable (show Continuous (fun x => jac R n x * D.profile t x) from hw.mul h₁)
  change |Z * exp (-rate e*t) - f 0*M| ≤ 0+ε
  unfold Z M
  rw [← b.projection p hn hf ht₀,← b.conserved p hn ht₀,← integral_const_mul,
    ← integral_sub ha (hb.const_mul _),zero_add]
  refine (abs_integral_le_integral_abs).trans ?_
  have he : (∫ x,δ*(1+jac R n x*D.profile t x) ∂μ) = ε := by
    rw [integral_const_mul,integral_add (integrable_const _) hb,b.conserved p hn ht₀]
    simp only [integral_const,probReal_univ,one_smul]
    exact div_mul_cancel₀ ε (by positivity : 1+M ≠ 0)
  rw [← he]
  exact integral_mono_ae (ha.sub (hb.const_mul _)).abs
    (((integrable_const _).add hb).const_mul δ) (b.carries.mono ht)

end Average
end
end PolarHeat.Harmonic
