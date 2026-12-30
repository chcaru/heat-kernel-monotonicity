/-
The transvection exponential is smooth and its initial differential is the identity.
-/
import PolarHeat.OddGenerators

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

open NormedSpace

def shift (v : TangentSpace 𝓘(ℝ,E) x) : X ≃ᵢ X := h.move (exp (R.P h x v))

def Exp (v : TangentSpace 𝓘(ℝ,E) x) : X := R.shift h x v x

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem Exp_ray (t : ℝ) :
    R.Exp h x (t • v) = h.move (flow (R.P h x v) t) x := by
  rw [Exp,shift,map_smul]
  rfl

theorem shift_rep : h.rep (R.shift h x v) = exp (R.P h x v) :=
  h.rep_move (by simpa using h.member (R.P_mem h x v) 1)

theorem Exp_image : b (R.Exp h x v) = exp (R.P h x v) (b x) := by
  rw [Exp,← h.apply,R.shift_rep]

theorem Exp_zero : R.Exp h x 0 = x := by
  apply h.inj
  rw [R.Exp_image h,map_zero,exp_zero]
  rfl

theorem Exp_smooth : ContMDiff 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) ∞ (R.Exp h x) := by
  refine h.move_smooth ?_ ?_ contMDiff_const
    (T := fun v => exp (R.P h x v))
  · exact contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp (R.P h x).contDiff)
  · intro v
    simpa using h.member (R.P_mem h x v) 1

theorem initial :
    mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) 0 v = v := by
  let T := TangentSpace 𝓘(ℝ,E) x
  have hd := ((R.Exp_smooth h x) 0).mdifferentiableAt (by simp)
  have hb := (h.smooth (R.Exp h x 0)).mdifferentiableAt (by simp)
  have he := mfderiv_comp (0 : T) hb hd
  rw [mfderiv_eq_fderiv] at he
  have hi := mdifferentiableAt_iff_differentiableAt.mp (hb.comp _ hd)
  have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hf : HasFDerivAt (b ∘ R.Exp h x) (fderiv ℝ (b ∘ R.Exp h x) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact hi.hasFDerivAt
  have ha := hf.comp_hasDerivAt (0:ℝ) hl
  have hc : HasDerivAt (fun t : ℝ => b (R.Exp h x (t • v))) (D (b := b) x v) 0 := by
    simp only [R.Exp_ray,h.move_apply (h.member (R.P_mem h x v) _)]
    simpa [R.P_action h] using (init (R.P h x v)).clm_apply (hasDerivAt_const (0:ℝ) (b x))
  have hu := ha.unique hc
  rw [he,R.Exp_zero h] at hu
  exact h.D_inj x hu

end Reflections

end
end PolarHeat.Riemann
