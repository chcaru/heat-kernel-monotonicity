/-
All distances are finite by explicit exponential paths, so we obtain
an ordinary metric space with the same topology. We use its distance
explicitly to avoid the ambient matrix distance on the subtype.
-/
import MetricHeat.EMetric
import MatrixHeat.Harmonic

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat Real
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

theorem Axes.join (h : Axes B) (a b : SU n) :
    letI := h.atlasData
    ∃ γ : ℝ → SU n, γ 0 = a ∧ γ 1 = b ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) ∞ γ := by
  letI := h.atlasData
  obtain ⟨Y,hY,he⟩ := log_exists (a⁻¹*b)
  refine ⟨fun s => a * ray Y hY.path s,?_,?_,?_⟩
  · have hz : ray Y hY.path 0 = 1 := by
      apply Subtype.ext
      change NormedSpace.exp ((0:ℝ) • Y) = 1
      rw [zero_smul,NormedSpace.exp_zero]
    simp only [hz,mul_one]
  · have h1 : ray Y hY.path 1 = a⁻¹*b := by
      apply Subtype.ext
      change NormedSpace.exp ((1:ℝ) • Y) = _
      rw [one_smul,he]
    simp only [h1,mul_inv_cancel_left]
  apply h.from_ambient
  apply contMDiff_iff_contDiff.mpr
  change ContDiff ℝ ∞ (fun s : ℝ => a.val * NormedSpace.exp (s • Y))
  exact contDiff_const.mul (exp_smooth.comp (contDiff_id.smul contDiff_const))

theorem Axes.finite (h : Axes B) (a b : SU n) : h.emetric.edist a b ≠ ⊤ := by
  letI := h.atlasData
  letI := h.bundle
  obtain ⟨γ,h0,h1,hd⟩ := h.join a b
  have hc := (hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiffOn (s := Set.Icc 0 1)
  have hl := riemannianEDist_le_pathELength hc h0 h1 zero_le_one
  rw [h.path_eq γ hc] at hl
  exact ne_of_lt (hl.trans_lt ENNReal.ofReal_lt_top)

@[implicit_reducible]
def Axes.space (h : Axes B) : MetricSpace (SU n) :=
  @EMetricSpace.toMetricSpace (SU n) h.emetric h.finite

theorem Axes.distance (h : Axes B) (a : SU n) (hX : PathInGroup X)
    (hT : Tangent X) (hm : Minimizing X) (hp : 0 < cost X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ √(cost X)) :
    h.space.dist (arc a X hX r) (arc a X hX s) = s-r := by
  have he := congrArg ENNReal.toReal (h.standardDistance a hX hT hm hp hr hrs hs)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hrs)] at he
  exact he

end
end HeatKernel.FirstFoot.MetricHeat
