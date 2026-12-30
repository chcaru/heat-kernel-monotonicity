/-
The radial lift of every open-cell endpoint lies inside one smooth injective metric window.
-/
import PolarHeat.CompactWindow
import PolarHeat.CellInterior
import PolarHeat.UniqueLift
import PolarHeat.RealizedMetricRoots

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

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

theorem cell_lift (a : F) {r : ℝ} (hr : 1 < r)
    (ha : InCell ((R.pair h x).periods hf) (r • a)) :
    Sole (R.Exp h x) (a : TangentSpace 𝓘(ℝ,E) x) ∧
    Parameters.Regular E (R.Exp h x) (a : TangentSpace 𝓘(ℝ,E) x) := by
  let g := R.metricRoots h x hf
  have hd := (g.M.cell g.T.mem).mp ha
  change dist x (R.Exp h x (r • (a : TangentSpace 𝓘(ℝ,E) x))) = ‖r • (a : TangentSpace 𝓘(ℝ,E) x)‖ at hd
  refine ⟨R.sole_of_beyond h x (a : TangentSpace 𝓘(ℝ,E) x) hr hd,
    Parameters.regular_of_positive (R.Exp_smooth h x) rfl ?_⟩
  constructor
  · intro u w
    change ⟪mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) a u,
      mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) a w⟫ = _
    exact real_inner_comm _ _
  intro w hw
  have hj := (R.central h x hf).nonfocal hr ha
  obtain ⟨c,hc,hl⟩ := ((R.pair h x).frame hf).lower hj
  have hh := hl w
  rw [← R.jacobi h x hf a w,← real_inner_self_eq_norm_sq] at hh
  exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw))).trans_le hh

def raySet {T : Type} [SMul ℝ T] (v : T) := (fun t : ℝ => t • v) '' Set.Icc (0:ℝ) 1

lemma ray_zero {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (v : T) :
    0 ∈ raySet v := ⟨0,by simp,zero_smul _ _⟩

lemma ray_mem {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (v : T) :
    v ∈ raySet v := ⟨1,by simp,one_smul _ _⟩

lemma ray_compact {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (v : T) :
    IsCompact (raySet v) := isCompact_Icc.image (continuous_id.smul continuous_const)

theorem cell_window (a : F) (ha : InCell ((R.pair h x).periods hf) a)
    (hs : Single ((R.pair h x).periods hf) a) :
    ∃ g U, Window E (R.Exp h x) g U ∧ raySet (a : TangentSpace 𝓘(ℝ,E) x) ⊆ U := by
  letI := (R.metricRoots h x hf).discrete
  obtain ⟨r,hr,hh⟩ := hs.beyond ha
  refine Parameters.window_on (ray_compact _) (ray_zero _) (R.Exp_smooth h x) rfl
    (R.induced_origin h x) (R.gauss h x) ?_ ?_ ?_
  · rw [R.Exp_zero]
    exact R.length_bound h x
  · rw [R.Exp_zero]
    exact R.shortest h x
  rintro _ ⟨t,ht,rfl⟩
  exact R.cell_lift h x hf (t • a) hr (by rw [smul_comm];exact hh.smul ht)
end Reflections

end
end PolarHeat.Riemann
