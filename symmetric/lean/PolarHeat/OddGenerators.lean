/-
Every odd generator is a tangent translation. The even generators are precisely the infinitesimal stabilizer.
-/
import PolarHeat.TangentTranslation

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

variable (x : X)

theorem orbit_arc (ha : A ∈ h.algebra) :
    ∃ v : TangentSpace 𝓘(ℝ,E) x, D (b := b) x v = A (b x) ∧
      R.J h x v = A * R.S h x - R.S h x * A := by
  let c := fun t => h.move (flow A t) x
  have hc : c 0 = x := by rw [show c 0 = h.move (flow A 0) x from rfl,start,h.move_one]
  obtain ⟨v,hv⟩ := arc_of_diff hc (((h.orbit_smooth ha x) 0).mdifferentiableAt (by simp))
  refine ⟨v,?_,?_⟩
  · have ht := hv.test h.smooth
    have hb : (fun t => b (c t)) = fun t => flow A t (b x) :=
      funext (fun t => h.move_apply (h.member ha t) x)
    rw [hb] at ht
    apply ht.unique
    simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) (b x))
  have ht := hv.test (R.S_smooth h)
  have he : (fun t => R.S h (c t)) = fun t => flow A t * R.S h x * flow A (-t) := by
    funext t
    have hi := R.S_natural h (h.move (flow A t)) x
    rw [h.rep_move (h.member ha t)] at hi
    rw [hi,mul_assoc,MatrixFlow.reverse,mul_one]
  rw [he] at ht
  apply ht.unique
  simpa [Pi.mul_def,sub_eq_add_neg] using ((init A).mul_const (R.S h x)).mul (neg_init A)

theorem P_surj (ha : A ∈ h.algebra) (hs : R.S h x * A = -(A * R.S h x)) :
    ∃ v, R.P h x v = A := by
  obtain ⟨v,-,hv⟩ := R.orbit_arc h x ha
  refine ⟨v,?_⟩
  change (2:ℝ)⁻¹ • (R.J h x v * R.S h x) = A
  rw [hv,hs,sub_neg_eq_add,add_mul,mul_assoc,R.involutive,mul_one,
    ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem stabilizer (ha : A ∈ h.algebra) :
    A (b x) = 0 ↔ Commute A (R.S h x) := by
  obtain ⟨v,hv,hj⟩ := R.orbit_arc h x ha
  rw [← hv,commute_iff_eq,← sub_eq_zero (a := A * R.S h x),← hj]
  constructor
  · intro he
    have hz := h.D_inj x (he.trans (map_zero _).symm)
    rw [hz,map_zero]
  · intro he
    have hd := R.J_action h x v
    rw [he,zero_apply,eq_comm] at hd
    exact (smul_eq_zero.mp hd).resolve_left (by norm_num)

end Reflections

end
end PolarHeat.Riemann
