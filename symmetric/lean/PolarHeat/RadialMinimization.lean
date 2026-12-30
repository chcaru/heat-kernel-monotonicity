/-
Radial segments are minimizing exactly when the endpoint distance equals the tangent norm.
-/
import PolarHeat.SegmentExponential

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

theorem length_bound : dist x (R.Exp h x v) ≤ ‖v‖ := by
  obtain ⟨r,hr,-,hs,-⟩ := R.around h x
  obtain ⟨s,hp,-,hd⟩ := scale_step hr ‖v‖
  have he : ∀ t ∈ Set.Icc (0:ℝ) 1, dist x (R.Exp h x (t • v)) ≤ t * ‖v‖ := by
    refine scaled_induction hp ?_ ?_
    · intro t ht ht'
      have hu : (t-0) * ‖v‖ < r := by
        rw [sub_zero]
        exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans_lt hd
      have hi := R.radial h x v hs ht.1 hu
      rw [zero_smul,R.Exp_zero h,sub_zero] at hi
      exact hi.le
    intro t _ _ _ h1
    have hu : (t-(t-s)) * ‖v‖ < r := by nlinarith [norm_nonneg v]
    have hh := R.radial h x v hs (sub_le_self _ hp.le) hu
    refine (dist_triangle _ (R.Exp h x ((t-s) • v)) _).trans ?_
    linarith
  simpa using he 1 (by simp)

theorem minimizes : Segment (fun t : ℝ => R.Exp h x (t • v)) ↔
    dist x (R.Exp h x v) = ‖v‖ := by
  constructor
  · intro hg
    obtain ⟨r,hr,-,hs,-⟩ := R.around h x
    obtain ⟨s,hp,h₁,hd⟩ := scale_step hr ‖v‖
    have hu := hg 0 (by simp) (2*s) ⟨by positivity,h₁⟩
    have hi := R.radial h x v hs (show 0 ≤ 2*s by positivity) (by rwa [sub_zero])
    rw [zero_smul,R.Exp_zero h,sub_zero] at hi
    dsimp only at hu
    rw [zero_smul,R.Exp_zero h,one_smul,zero_sub,abs_neg,abs_of_pos (by positivity),hi] at hu
    exact (mul_left_cancel₀ (by positivity : 2*s ≠ 0) hu).symm
  intro he
  let f := R.Exp h x
  have hl (s t : ℝ) : dist (f (s • v)) (f (t • v)) ≤ |s-t| * ‖v‖ := by
    unfold f
    rw [R.along,abs_sub_comm,← Real.norm_eq_abs,← norm_smul]
    exact R.length_bound h _ _
  intro s hs t ht
  simp only [zero_smul,one_smul,R.Exp_zero h,he]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  refine (hl s t).antisymm ?_
  have hs' := hl 0 s
  have ht' := hl t 1
  unfold f at hs' ht'
  rw [zero_smul,R.Exp_zero h,zero_sub,abs_neg,abs_of_nonneg hs.1] at hs'
  rw [one_smul,abs_of_nonpos (sub_nonpos.mpr ht.2)] at ht'
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith [dist_triangle x (R.Exp h x (s • v)) (R.Exp h x v),
    dist_triangle (R.Exp h x (s • v)) (R.Exp h x (t • v)) (R.Exp h x v)]

end Reflections

end
end PolarHeat.Riemann
