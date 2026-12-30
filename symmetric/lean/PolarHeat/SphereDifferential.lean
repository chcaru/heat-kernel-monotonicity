/-
The differential in the radial direction and on the orthogonal complement, also at the origin.
-/
import PolarHeat.SphereExponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

open MatrixFlow

variable [FiniteDimensional ℝ E] [Nonempty (UnitVec F)]

lemma radial (x : UnitVec E) (u : UnitVec F) (t : ℝ) :
    fderiv ℝ (s.endpoint x) (t • u.val) u.val =
      (-sin t) • x.val + cos t • s.up x u.val := by
  have hh := ((s.endpoint_smooth x).differentiable (by simp) (t • u.val)).hasFDerivAt
  have hd := hh.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const u.val)
  have hu := s.circle_deriv x u 1 t
  simp only [one_smul,Function.comp_def,s.endpoint_line] at hd
  simp only [velocity,mul_one] at hu
  exact hd.unique hu

lemma at_origin (x : UnitVec E) (v : F) : fderiv ℝ (s.endpoint x) 0 v = s.up x v := by
  obtain ⟨u,hu⟩ := direction v
  have hh := s.radial x u 0
  simp at hh
  rw [← hu,map_smul,hh,map_smul]

lemma perp_deriv {u : UnitVec F} {v : F} (x : UnitVec E) (t : ℝ) (hv : ⟪u.val,v⟫ = 0) :
    fderiv ℝ (s.endpoint x) (t • u.val) v = sinc t • s.up x v := by
  by_cases ht : t = 0
  · simp [ht,s.at_origin]
  let a := fun z : ℝ => t • u.val + z • v
  have ha : HasDerivAt a v 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (t • u.val)
  have h₀ : a 0 = t • u.val := by simp [a]
  have hn : ‖a 0‖ = |t| := by rw [h₀,norm_smul,u.property,mul_one,Real.norm_eq_abs]
  have hp : ‖a 0‖ ≠ 0 := hn.symm ▸ abs_ne_zero.mpr ht
  have h₁ := ha.norm_sq.sqrt (pow_ne_zero 2 hp)
  have h₂ : HasDerivAt (fun z => ‖a z‖) 0 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _),h₀,real_inner_smul_left,hv] using h₁
  have hc := h₂.cos.smul_const x.val
  have hs := h₂.sin.div h₂ hp
  have hb : HasDerivAt (fun z => sinc ‖a z‖) 0 0 := by
    have h₃ : (fun z => sinc ‖a z‖) =ᶠ[𝓝 0] fun z => sin ‖a z‖ / ‖a z‖ := by
      filter_upwards [h₂.continuousAt.eventually_ne hp] with z hz using sinc_of_ne_zero hz
    exact (show HasDerivAt (fun z => sin ‖a z‖ / ‖a z‖) 0 0 by simpa using! hs).congr_of_eventuallyEq h₃
  have hu := (s.up x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) ha
  have hg := ((s.endpoint_smooth x).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) ha
  have he := hg.unique (hc.add (hb.smul hu))
  have hε : sinc |t| = sinc t := by rcases abs_choice t with h|h <;> simp [h]
  rw [h₀] at he
  simpa [norm_smul,u.property,hε] using he
end Frames
end
end PolarHeat.Round
