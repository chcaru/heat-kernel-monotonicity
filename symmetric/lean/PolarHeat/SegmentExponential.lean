/-
Every minimizing segment has a single lift to a radial geodesic, with the terminal parameter included.
-/
import PolarHeat.ExponentialChart
import PolarHeat.ExtendSegment

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open LocalFlats

/-- Includes the terminal parameter, even when the endpoint lies in the cut locus. -/
theorem straight {γ : ℝ → X} (hg : Segment γ) :
    ∃ v : TangentSpace 𝓘(ℝ,E) (γ 0), ‖v‖ = dist (γ 0) (γ 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = R.Exp h (γ 0) (t • v) := by
  obtain ⟨r,hr,hR,hs,ho⟩ := R.around h (γ 0)
  let d := dist (γ 0) (γ 1)
  obtain ⟨u,hu,hu',hd⟩ := scale_step hr d
  have hp : 0 < 2*u := by positivity
  have h₂ : 2*u ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hu'⟩
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have he := LocalFlats.advance hg h₀ h₂ hp.le
  rw [sub_zero] at he
  obtain ⟨w,hw,hn⟩ := ho _ (he.trans_lt hd)
  let v := (2*u)⁻¹ • w
  have hv : ‖v‖ = d := by
    rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      hn,he,inv_mul_cancel_left₀ hp.ne']
  have hj : R.Exp h (γ 0) ((2*u) • v) = γ (2*u) := by
    unfold v
    rw [smul_inv_smul₀ hp.ne',hw]
  refine ⟨v,hv,scaled_induction hu ?_ ?_⟩
  · intro t ht hle
    have ha := LocalFlats.advance hg h₀ ht ht.1
    rw [sub_zero] at ha
    have hb := R.radial h (γ 0) v hs ht.1 (by
      rw [sub_zero,hv]
      exact (mul_le_mul_of_nonneg_right hle dist_nonneg).trans_lt hd)
    rw [zero_smul,R.Exp_zero h,sub_zero,hv] at hb
    have hc := R.radial h (γ 0) v hs hle (by
      rw [hv]
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) dist_nonneg).trans_lt hd)
    rw [hj,hv] at hc
    exact R.unique.between _ _ _ _ ((he.trans_lt hd).trans_le hR) (hg.between ht h₂ hle)
      (by rw [hb,hc,he]; unfold d; ring) (ha.trans hb.symm)
  intro t ht hlt ha hb
  have h₃ : t-2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have h₄ : t-u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have hc : R.s (γ (t-u)) (γ (t-2*u)) = γ t := by
    apply R.metric.reverse
    · rw [dist_comm,LocalFlats.advance hg h₃ h₄ (by linarith)]
      exact lt_of_eq_of_lt (by unfold d; ring) (hd.trans_le hR)
    · rw [dist_comm (γ (t-u)) (γ (t-2*u)),LocalFlats.advance hg h₃ h₄ (by linarith),
        LocalFlats.advance hg h₄ ht (by linarith)]
      ring
    rw [dist_comm (γ (t-u)) (γ (t-2*u)),LocalFlats.advance hg h₃ h₄ (by linarith),
      LocalFlats.advance hg h₃ ht (by linarith)]
    ring
  rw [ha,hb,R.reversal,show 2*(t-u)-(t-2*u) = t by ring] at hc
  exact hc.symm

theorem shortest (y : X) : ∃ v, R.Exp h x v = y ∧ ‖v‖ = dist x y := by
  obtain ⟨γ,hg,hx,hy⟩ := R.joined x y
  subst x y
  obtain ⟨v,hn,hv⟩ := R.straight h hg
  exact ⟨v,by simpa using (hv 1 (by simp)).symm,hn⟩

end Reflections

end
end PolarHeat.Riemann
