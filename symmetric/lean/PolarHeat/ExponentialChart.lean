/-
A neighborhood of every center is covered by short radial segments of the transvection exponential.
-/
import PolarHeat.SubmersionOpen
import PolarHeat.SymmetricGeodesic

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

open Metric

theorem Exp_open :
    Filter.map (R.Exp h x) (𝓝 0) = 𝓝 x := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hi : Function.Surjective
      (mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) 0) :=
    fun v => ⟨v,R.initial h x v⟩
  exact (open_of_surjective ((R.Exp_smooth h x) 0) hi).trans (congrArg _ (R.Exp_zero h x))

theorem around :
    ∃ r > 0, r ≤ R.r ∧
      (∀ w : TangentSpace 𝓘(ℝ,E) x, ‖w‖ < r → dist x (R.Exp h x w) = ‖w‖) ∧
      ∀ y, dist x y < r → ∃ v, R.Exp h x v = y ∧ ‖v‖ = dist x y := by
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (R.distance_near h x)
  have hu : ∀ᶠ y in 𝓝 x, ∃ v, R.Exp h x v = y ∧ ‖v‖ = dist x y := by
    rw [← R.Exp_open h x,Filter.eventually_map]
    filter_upwards [R.distance_near h x] with v hv using ⟨v,rfl,hv.symm⟩
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min R.r (min s t),lt_min R.positive (lt_min hs ht),min_le_left _ _,?_,?_⟩
  · intro w hw
    exact hs' (by rw [mem_ball,dist_zero_right]; exact (lt_min_iff.mp
      (lt_min_iff.mp hw).2).1)
  · intro y hy
    exact ht' (by rw [mem_ball,dist_comm]; exact (lt_min_iff.mp (lt_min_iff.mp hy).2).2)

theorem radial {r : ℝ} (hs : ∀ w, ‖w‖ < r → dist x (R.Exp h x w) = ‖w‖)
    {s t : ℝ} (hst : s ≤ t) (hd : (t-s)*‖v‖ < r) :
    dist (R.Exp h x (s • v)) (R.Exp h x (t • v)) = (t-s)*‖v‖ := by
  have hm : ‖(t-s) • v‖ = (t-s)*‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hst)]
  rw [R.along,hs _ (hm.trans_lt hd),hm]

end Reflections

end
end PolarHeat.Riemann
