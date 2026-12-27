/-
The two-point kernel is jointly smooth, including over all singular
spectra. Its values decay locally uniformly off the diagonal.
-/
import MatrixHeat.TwoPoint

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

def spaceTime (hn : 0 < n) (p : ℝ × Mat n × Mat n) : ℝ :=
  (joint hn (p.1,star p.2.1 * p.2.2)).re

theorem spaceTime_smooth (hn : 0 < n) (p : ℝ × Mat n × Mat n) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (spaceTime hn) p := by
  let A := fun p : ℝ × Mat n × Mat n => (p.1,star p.2.1 * p.2.2)
  have hs : ContDiff ℝ ∞ (star : Mat n → Mat n) :=
    (starL' ℝ : Mat n ≃L[ℝ] Mat n).contDiff
  have ha : ContDiff ℝ ∞ A :=
    contDiff_fst.prodMk ((hs.comp (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_snd.comp contDiff_snd))
  exact Complex.reCLM.contDiff.contDiffAt.comp p
    ((joint_smooth hn (A p) hp).comp p ha.contDiffAt)

theorem spaceTime_value (hn : 0 < n) (ht : 0 < t) (a x : SU n) :
    spaceTime hn (t,a.val,x.val) = heat t a x := by
  change (field hn t (a⁻¹*x).val).re = _
  rw [field_value hn ht,Complex.ofReal_re]
  rfl

theorem paired_limit {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (a x : G) :
    Tendsto (fun p : ℝ × G × G => (p.1,p.2.1⁻¹*p.2.2))
      ((𝓝[>] 0) ×ˢ 𝓝 (a,x)) ((𝓝[>] 0) ×ˢ 𝓝 (a⁻¹*x)) := by
  have hc : Continuous (fun p : G × G => p.1⁻¹*p.2) :=
    continuous_fst.inv.mul continuous_snd
  exact tendsto_fst.prodMk ((hc.tendsto (a,x)).comp tendsto_snd)

theorem off_diagonal (hn : 0 < n) (k : ℕ) (a x : SU n) (hx : a ≠ x) :
    Tendsto (fun p : ℝ × SU n × SU n => heat p.1 p.2.1 p.2.2 / p.1^k)
      ((𝓝[>] 0) ×ˢ 𝓝 (a,x)) (𝓝 0) := by
  have he : a⁻¹*x ≠ 1 := mt eq_of_inv_mul_eq_one hx
  have h := (rapid hn k (a⁻¹*x) he).comp (paired_limit a x)
  simpa only [Function.comp_def,heat] using h

end
end HeatKernel.FirstFoot.MatrixHeat
