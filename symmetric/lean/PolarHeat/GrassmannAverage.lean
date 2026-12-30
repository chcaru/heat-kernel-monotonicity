/-
Parseval’s identity computes the trace and the second moments of every coefficient.
-/
import PolarHeat.GrassmannScalar

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Orbit
variable (p : Orbit V)

theorem trace_average {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℝ}
    (hr : ∀ g, ‖p.f g‖^2 = r) : (∑ i, ⟪b i,p.average (b i)⟫) = r := by
  have ht : ∀ i, ⟪b i,p.average (b i)⟫ = ∫ g, ⟪p.f g,b i⟫ ^ 2 ∂probability := by
    intro i
    rw [p.form]
    simp only [sq]
  simp_rw [ht]
  rw [← integral_finsetSum (f := fun i g => ⟪p.f g,b i⟫ ^ 2) univ (fun i _ =>
    integrable ((p.cont.inner (𝕜 := ℝ) (continuous_const (y := b i))).pow 2))]
  simp_rw [b.sum_sq_inner_left,hr]
  simp

theorem value {r : ℝ} (hr : ∀ g, ‖p.f g‖^2 = r) (hn : 0 < finrank ℝ V) (v : V) :
    p.average v = (r / (finrank ℝ V : ℝ)) • v := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨c,hc⟩ := p.scalar hn
  have h := p.trace_average b hr
  simp only [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,
    mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [hc,← h,mul_div_cancel_left₀ _ (by positivity : (finrank ℝ V : ℝ) ≠ 0)]

theorem square {r : ℝ} (hr : ∀ g, ‖p.f g‖^2 = r) (hn : 0 < finrank ℝ V) (v : V) :
    ∫ g, ⟪p.f g,v⟫^2 ∂probability = r / (finrank ℝ V : ℝ) * ‖v‖^2 := by
  simp_rw [sq (⟪_,_⟫)]
  rw [← p.form, p.value hr hn,real_inner_smul_right,real_inner_self_eq_norm_sq]

end Orbit

end
end PolarHeat.Grassmann
