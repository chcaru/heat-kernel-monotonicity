/-
A single injective coordinate window around a compact family of regular shortest lifts.
-/
import PolarHeat.ShortestLift
import PolarHeat.ExtendTensor

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

omit [FiniteDimensional ℝ E] in
theorem Parameters.window_on {S : Set T} (sc : IsCompact S) (sz : 0 ∈ S)
    (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)
    (hd : Module.finrank ℝ T = Module.finrank ℝ E)
    (ho : induced E φ 0 = innerSL ℝ)
    (hg : ∀ v, induced E φ v v = innerSL ℝ v)
    (hb : ∀ v, dist (φ 0) (φ v) ≤ ‖v‖)
    (hs : ∀ x, ∃ w, φ w = x ∧ ‖w‖ = dist (φ 0) x)
    (ha : ∀ a ∈ S, Sole φ a ∧ Regular E φ a) :
    ∃ g U, Window E φ g U ∧ S ⊆ U := by
  let A := {a | Sole φ a ∧ Positive (induced E φ a)}
  have hS : S ⊆ interior A := by
    intro a h
    obtain ⟨hy,hr⟩ := ha _ h
    exact mem_interior_iff_mem_nhds.mpr ((hy.near s hr).and (hr.positive_near s))
  obtain ⟨g,hg',he⟩ := Geometry.normalize_on (induced_smooth s) ho sc sz
    isOpen_interior hS (fun _ hy => (show _ ∈ A from interior_subset hy).2)
  let U := interior {a | g a = induced E φ a} ∩ interior A
  have hU : S ⊆ U := fun a hy => ⟨mem_interior_iff_mem_nhds.mpr (he _ hy),hS hy⟩
  have one (a) (hy : a ∈ U) : Sole φ a := (show a ∈ A from interior_subset hy.2).1
  have eq (a) (hy : a ∈ U) : g a = induced E φ a := by
    have hz := interior_subset hy.1
    exact hz
  refine ⟨g,U,⟨isOpen_interior.inter isOpen_interior,hU sz,s,
    fun a h₁ b h₂ hab => (one a h₁).one (one b h₂) hab,hd,hg',
    fun _ hy => eq _ hy,fun a hy => (DFunLike.congr_fun (eq _ hy) a).trans (hg a),?_⟩,hU⟩
  intro a hy
  obtain ⟨w,hw,hw'⟩ := hs (φ a)
  rw [dist_comm,← hw']
  have hh : ‖w‖ ≤ ‖a‖ := hw'.trans_le (hb _)
  rw [one _ hy w hw hh]
end
end PolarHeat.Riemann
