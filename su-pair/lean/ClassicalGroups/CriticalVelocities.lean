/-
The radical is exactly the space of all velocities of curves in the critical set.
-/
import ClassicalGroups.CriticalChart

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open MetricHeat

def velocity (t : ℝ) (P : SU 3) (X : Mat 3) :=
  ∃ f : ℝ → SU 3, f 0 = P ∧ HasDerivAt (fun s => (f s).val) (P.val * X) 0 ∧
    ∀ᶠ s in 𝓝 0, stationary t (f s)

theorem rad_velocity (ht : 0 < t) (hp : stationary t P) (hx : radical t P X) :
    velocity t P X := by
  let f := fun s => P * ray X hx.1.path s
  have h0 : f 0 = P := by
    apply Subtype.ext
    change P.val * NormedSpace.exp ((0:ℝ) • X) = _
    rw [zero_smul,NormedSpace.exp_zero,mul_one]
  have he := (hasDerivAt_id' (0:ℝ)).smul_const X
  rw [one_smul] at he
  have hd : HasDerivAt (fun s => NormedSpace.exp (s • X)) X (0:ℝ) :=
    (exp_strict (A:=Mat 3)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (zero_smul _ _).symm
  refine ⟨f,h0,hd.const_mul P.val,?_⟩
  have hh : Tendsto (fun s : ℝ => s • X) (𝓝 0) (𝓝 0) := by
    simpa using he.continuousAt.tendsto
  filter_upwards [hh.eventually (patch_critical ht hp)] with s hs
  exact (hs ((directions 3).smul_mem s hx.1) _ rfl).mpr ((rad t P).smul_mem s hx)

theorem velocity_rad (ht : 0 < t) (hp : stationary t P) (hv : velocity t P X) :
    radical t P X := by
  obtain ⟨f,hf,hd,hs⟩ := hv
  let u := fun s => chart P (f s).val
  have hu : u 0 = 0 := by simp [u,hf,chart_identity]
  have hh : HasDerivAt u X 0 := by
    have h1 := hd.const_mul (star P.val)
    rw [← mul_assoc,left_unit,one_mul] at h1
    have h2 := (exp_strict (A := Mat 3)).to_localInverse.hasFDerivAt
    rw [NormedSpace.exp_zero] at h2
    exact h2.comp_hasDerivAt_of_eq 0 h1 (by rw [hf,left_unit])
  have h0 : Tendsto (fun s => (f s).val) (𝓝 0) (𝓝 P.val) := by
    simpa only [hf] using hd.continuousAt.tendsto
  apply (rad t P).closed_of_finiteDimensional.mem_of_tendsto hh.tendsto_slope_zero_right
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds (h0.eventually (chart_right ht hp))] with s h1 h2
  rw [hu,sub_zero,zero_add]
  exact (rad t P).smul_mem _ (h2.2.2.2.mp ⟨_,rfl,h1⟩)

theorem radical_iff_velocity (ht : 0 < t) (hp : stationary t P) (X : Mat 3) :
    radical t P X ↔ velocity t P X := ⟨rad_velocity ht hp, velocity_rad ht hp⟩
end
end HeatKernel.FirstFoot.Triangle
