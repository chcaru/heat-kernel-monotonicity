/-
Solve the ordinary first transport equation on the regular set. The unknown is an arbitrary smooth coefficient, not a prescribed formula.
-/
import PolarHeat.RadialPrimitive

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


variable [FiniteDimensional ℝ V]

def Star (R : ι → Factor V) (x : V) := ∀ i, |⟪(R i).a,x⟫| < 1

structure TransportInput (R : ι → Factor V) (A : V → ℝ) : Prop where
  smooth : ∀ x, Star R x → ContDiffAt ℝ 1 A x
  law : ∀ x, Generic R x → A x + D x A x = radialOp R (amp R) x / amp R x

variable {A : V → ℝ}

lemma TransportInput.ray (ha : TransportInput R A) {t : ℝ} (h : Generic R (t • x)) :
    HasDerivAt (fun s => s*A (s • x))
      (radialOp R (amp R) (t • x) / amp R (t • x)) t := by
  have hd := ((ha.smooth _ fun i => (h i).2).differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  rw [← ha.law _ h]
  simpa only [D,map_smul,smul_eq_mul,one_mul,Function.comp_def] using!
    (hasDerivAt_id' t).mul (hd.comp_hasDerivAt t hs)

omit [FiniteDimensional ℝ V] in
lemma entry_scale (r : ℝ) (f : Fin 3 → V) (x : V) (i) (t : ℝ) :
    entry r f (t • x) i = t * entry r f x i := real_inner_smul_right ..

theorem Data.interior_formula (h : Data (n := 2) r 2 0 1 f R L) (hs : Simple R)
    (ha : TransportInput R A) (hx : Inside r f x) :
    A x = primitive (entry r f x 0) (entry r f x 1) (entry r f x 2) / r := by
  let F (t : ℝ) := t*A (t • x) -
    t*primitive (t*entry r f x 0) (t*entry r f x 1) (t*entry r f x 2) / r
  have hc : ContinuousAt A 0 := (ha.smooth 0 (fun _ => by simp)).continuousAt
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hy : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ht.smul_const x
  have hz : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [F,zero_mul,zero_div,sub_zero] using!
      (ht.mul (hc.tendsto.comp hy)).sub ((primitive_zero hx).div_const r)
  have hd (t : ℝ) (hp : 0 < t) (ht' : t ≤ 1) : HasDerivAt F 0 t := by
    have hv : Inside r f (t • x) := by
      simp only [Inside,entry_scale]
      exact Interior.shrink hx hp ht'
    apply ((ha.ray (h.generic hs hv)).sub ((primitive_deriv hx hp ht').div_const r)).congr_deriv
    simp only [h.transport_ratio hs hv,entry_scale,rhs,sub_self]
  simpa only [F,one_smul,one_mul,sub_eq_zero] using constant hd hz
end
end PolarHeat.ClassicalType
