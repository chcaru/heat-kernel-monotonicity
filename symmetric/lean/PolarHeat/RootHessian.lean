/-
The vertical second derivative of an invariant function at a regular vector.
-/
import PolarHeat.AngularVariation
import PolarHeat.AngularVelocity
import PolarHeat.SecondRules

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable {q : M.Orbit X} {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Real
variable [CompactSpace X] [FiniteDimensional ℝ T]
    {f : X → ℝ} (hf : q.Invariant f) (i : M.Root F) {z : T}
    (hz : z ∈ M.joint i.1) (hn : ‖z‖ = 1)
include hf hz hn

theorem Invariant.transverse_relation (v : F) (hd : Differentiable ℝ (q.centered f v)) (s : ℝ) :
    fderiv ℝ (q.centered f v) (s • z)
      ((-s * cos ⟪M.weight h i,v⟫) • (M.weight h i : T) +
        sin ⟪M.weight h i,v⟫ • z) = 0 := by
  obtain ⟨L,ha,hl⟩ := hf.angular (M.rotation_mem h i z) v (s • z)
  rw [M.angular_velocity h i hz hn v s] at ha
  exact ((fixed_line (hd _) _).unique (hl _)).trans ha

theorem Invariant.vertical (v : F) (hd : ContDiff ℝ 2 (q.centered f v))
    (hs : sin ⟪M.weight h i,v⟫ ≠ 0) :
    second (q.centered f v) 0 z z = cot ⟪M.weight h i,v⟫ *
      fderiv ℝ (q.centered f v) 0 (M.weight h i) := by
  let a := ⟪M.weight h i,v⟫
  have hh := (((hasDerivAt_id' (0:ℝ)).neg.mul_const (cos a)).mul
    (fixed_second hd 0 z (M.weight h i))).add ((fixed_second hd 0 z z).const_mul (sin a))
  have he := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards with t
    simpa only [a,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,zero_add,map_add,map_smul,smul_eq_mul]
      using (hf.transverse_relation h i hz hn v (hd.differentiable (by norm_num)) t)))
  simp only [a,Pi.neg_apply,zero_smul,neg_zero,zero_mul,add_zero] at he
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linarith only [he]
end Orbit
end SymmetricPair
end
end PolarHeat
