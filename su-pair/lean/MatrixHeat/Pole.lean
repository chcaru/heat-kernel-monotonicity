/-
The trace deficit is nonnegative and singles out the identity.
Its expectation under the Haar density is precisely the first
peak deficit already controlled on the torus.
-/
import MatrixHeat.WeylFormula
import MatrixHeat.Source

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

def gap (g : SU n) : ℝ := n - g.val.trace.re

theorem gap_cont : Continuous (gap (n := n)) :=
  continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val.matrix_trace)

theorem gap_class : ClassFunction (gap (n := n)) := by
  intro g h U he
  have ht : g.val.trace = h.val.trace := by
    rw [← trace_conj U h.val,← he,mul_assoc,U.property.2,mul_one]
  rw [gap,gap,ht]

theorem gap_diag (hu : ∑ i, u i = 0) : gap (diag u hu) = spread u := by
  change (n:ℝ) - (point u).trace.re = _
  rw [point,Matrix.trace_diagonal,Complex.re_sum]
  simp only [spread,peak,Complex.one_re,Pi.zero_apply,matchPhase,zeta_phase,
    show phase 0 = 1 by simp [phase],map_one,mul_one,Function.comp_apply,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem gap_nonneg (g : SU n) : 0 ≤ gap g := by
  obtain ⟨v,hv,U,hu⟩ := coordinates g.property
  rw [gap_class g (diag v hv) U hu,gap_diag]
  exact spread_nonneg v

theorem gap_zero (g : SU n) (h : gap g = 0) : g = 1 := by
  obtain ⟨v,hv,U,hu⟩ := coordinates g.property
  rw [gap_class g (diag v hv) U hu,gap_diag] at h
  have hd : point v = point 0 := by
    unfold point
    congr 1
    funext i
    simpa only [Function.comp_apply,zeta_phase] using spread_zero h i
  apply Subtype.ext
  change g.val = 1
  rw [hd,point_zero,mul_one] at hu
  rw [← mul_one g.val,← U.property.2,← mul_assoc,hu,U.property.2]

theorem jacobian_density (b : Fin n) (t : ℝ) (x : Vec n) :
    jacobian b x * density t (groupPoint b x) = law b t x := by
  rw [jacobian,law,Geometric.sample,Geometric.den]
  ring

theorem haar_mass (hn : 0 < n) (ht : 0 < t) : (∫ g, density t g ∂haar hn) = 1 := by
  let b : Fin n := ⟨0,hn⟩
  rw [weyl_real hn b (density_cont hn ht) (density_conjugate hn ht)]
  simp only [jacobian_density,law_mass b ht]

theorem gap_limit (hn : 0 < n) :
    Tendsto (fun t => ∫ g, density t g * gap g ∂haar hn) (𝓝[>] 0) (𝓝 0) := by
  let b : Fin n := ⟨0,hn⟩
  refine (spread_limit b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hc : Continuous (fun g => density t g * gap g) := (density_cont hn ht).mul gap_cont
  have hi : ClassFunction (fun g => density t g * gap g) := fun g h U e =>
    congrArg₂ (· * ·) (density_conjugate hn ht g h U e) (gap_class g h U e)
  rw [weyl_real hn b hc hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,jacobian_density,show gap (groupPoint b x) = spread (chart b x) from
    gap_diag (chart_sum b x)]

theorem haar_source (hn : 0 < n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : SU n → E} (hf : Continuous F) :
    Tendsto (fun t => ∫ g, density t g • F g ∂haar hn) (𝓝[>] 0) (𝓝 (F 1)) := by
  letI := su_compact hn
  refine concentrate isCompact_univ (Eventually.of_forall fun _ => trivial) gap_cont
    (fun x _ => gap_nonneg x) hf (fun g _ h => congrArg F (gap_zero g h))
    (fun _ h => density_nonneg hn h) ?_ (fun _ h => haar_mass hn h) (gap_limit hn)
  intro s hs
  have hw := density_cont hn hs
  exact ⟨haar_integrable hn hw,haar_integrable hn (hw.mul gap_cont),
    haar_integrable hn (hw.smul hf)⟩

end
end HeatKernel.FirstFoot.MatrixHeat
