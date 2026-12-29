/-
Limits of both the drift and the contracted log-Jacobian Hessian
along an interior approach to an arbitrary closed face.
-/
import PolarHeat.FaceDirections
import PolarHeat.WallLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {F : Set (Mirror V)} {x c p : V} {r : Factor V} {u : Field V} {z : ℝ × V}

lemma space_line (z : ℝ × V) (v : V) :
    Tendsto (fun t : ℝ => z + t • spatial v) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (fun t : ℝ => z + t • spatial v) := by fun_prop
  simpa only [zero_smul, add_zero] using
    (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma along_cont (hu : ContDiff ℝ ∞ u) (z : ℝ × V) (v : V) :
    Tendsto (fun t : ℝ => u (z + t • spatial v)) (𝓝[>] 0) (𝓝 (u z)) :=
  hu.continuous.continuousAt.tendsto.comp (space_line z v)

lemma Regular.drift (hr : Regular F r) (hf : F.Finite)
    (hx : z.2 ∈ region F) (hc : InteriorPoint F c)
    (hu : ContDiff ℝ ∞ u) (hn : r.Neumann u) :
    Tendsto (fun t : ℝ => r.drift u (z + t • spatial (c-z.2))) (𝓝[>] 0) (𝓝 (r.drift u z)) := by
  have hi := approach hf hx hc
  let v := c - z.2
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, r.m * π * cot (r.phase (z.2 + t • v)) *
      D (spatial r.a) u (z + t • spatial v) = r.drift u (z + t • spatial v) := by
    filter_upwards [hi] with t ht
    rw [Factor.drift, if_neg (show ¬r.Singular (z + t • spatial v).2 from hr _ ht)]
    rfl
  refine Tendsto.congr' he ?_
  by_cases hs : r.Singular z.2
  · exact (r.drift_limit hn hu hs (hr.inward_ne hs hi)).mono_left (nhdsGT_le_nhdsNE 0)
  rw [Factor.drift, if_neg hs]
  simpa only [zero_smul, add_zero] using
    ((r.cot_deriv z.2 v hs).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul (along_cont (smoothD hu (spatial r.a)) z v)

lemma Regular.hessian (hr : Regular F r) (hf : F.Finite)
    (hx : x ∈ region F) (hc : InteriorPoint F c) (hp : Tangent F x p) :
    Tendsto (fun t : ℝ => r.weight (x + t • (c-x)) * ⟪r.a,p⟫)
      (𝓝[>] 0) (𝓝 (r.weight x * ⟪r.a,p⟫)) := by
  by_cases hs : r.Singular x
  · simp [hr.tangent hf hx hc hp hs]
  have hn : sin (r.phase (x + (0 : ℝ) • (c-x))) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 (show sin (r.phase x) ≠ 0 from hs)
  have hc' : ContinuousAt (fun t : ℝ => r.weight (x + t • (c-x))) 0 := by
    unfold Factor.weight
    exact continuousAt_const.div (by unfold Factor.phase; fun_prop) hn
  simpa only [zero_smul, add_zero] using
    (hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const ⟪r.a,p⟫
end
end PolarHeat.PDE
