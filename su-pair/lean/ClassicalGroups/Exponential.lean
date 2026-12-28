/-
Every skew-adjoint fixed direction exponentiates in the determinant-one
group. Squaring the half-step handles the real orientation.
-/
import ClassicalGroups.Compact

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open NormedSpace

local instance ratOp : NormedAlgebra ℚ (Op E) := NormedAlgebra.restrictScalars ℚ ℝ (Op E)

variable {T : Anti E} {A X : Op E}

def Anti.ringMap (T : Anti E) : Op E →+* Op E where
  toFun := T.twist
  map_zero' := T.twistMap.map_zero
  map_one' := T.twist_one
  map_add' := T.twist_add
  map_mul' := T.twist_mul

theorem exp_motion (h : X ∈ T.lie) :
    ∃ U : Motion E, Respects T U ∧ ∀ x, U x = NormedSpace.exp X x := by
  have ha : star (NormedSpace.exp X) * NormedSpace.exp X = 1 := by
    rw [star_exp, Anti.skew h,← exp_add_of_commute (Commute.refl X).neg_left,neg_add_cancel,
      NormedSpace.exp_zero]
  have hb : NormedSpace.exp X * star (NormedSpace.exp X) = 1 := by
    rw [star_exp, Anti.skew h,← exp_add_of_commute (Commute.refl X).neg_right,add_neg_cancel,
      NormedSpace.exp_zero]
  obtain ⟨U,hU⟩ := of_unitary ha hb
  refine ⟨U,?_,hU⟩
  have hh : T.twist (NormedSpace.exp X) = NormedSpace.exp (T.twist X) :=
    NormedSpace.map_exp T.ringMap (twist_cont T) X
  rw [Anti.fixed h] at hh
  intro x
  rw [hU,hU,← T.twist_act,hh]

theorem exp_mem (h : X ∈ T.lie) : NormedSpace.exp X ∈ Set.range (rep (T := T)) := by
  let Y := (1/2:ℝ) • X
  obtain ⟨U,hU,he⟩ := exp_motion (T.lie.smul_mem (1/2:ℝ) h)
  obtain ⟨B,hb⟩ := Packet.full hU
  have hd : determinant (U * U) = 1 := by
    rw [det_mul,B.det hU hb,← pow_two,← pow_mul,mul_comm,pow_mul,neg_sq,one_pow,one_pow]
  refine ⟨⟨U*U,fun x => by rw [motion_mul,hU,hU,motion_mul],hd⟩,?_⟩
  have hxy : Y + Y = X := by rw [← add_smul]; norm_num
  conv_rhs => rw [← hxy,exp_add_of_commute (Commute.refl Y)]
  ext x
  change U (U x) = NormedSpace.exp Y (NormedSpace.exp Y x)
  rw [he,he]

def ray (h : X ∈ T.lie) (s : ℝ) : group T := (exp_mem (T.lie.smul_mem s h)).choose

@[simp] theorem rep_ray (h : X ∈ T.lie) (s : ℝ) : rep (ray h s) = NormedSpace.exp (s • X) :=
  (exp_mem (T.lie.smul_mem s h)).choose_spec

@[simp] theorem ray_zero (h : X ∈ T.lie) : ray h 0 = 1 := by
  apply rep_injective
  simp

theorem ray_add (h : X ∈ T.lie) (s t : ℝ) : ray h (s+t) = ray h s * ray h t := by
  apply rep_injective
  rw [rep_mul,rep_ray,rep_ray,rep_ray,add_smul,
    exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]

theorem ray_deriv (h : X ∈ T.lie) (P : group T) (s : ℝ) :
    HasDerivAt (fun u => rep (P * ray h u)) (rep (P * ray h s) * X) s := by
  simp only [rep_mul,rep_ray,mul_assoc]
  exact (hasDerivAt_exp_smul_const X s).const_mul (rep P)

@[fun_prop] theorem ray_continuous (h : X ∈ T.lie) : Continuous (ray h) := by
  apply rep_embedding.isInducing.continuous_iff.mpr
  exact continuous_iff_continuousAt.mpr fun s => by
    simpa only [Function.comp_def,one_mul] using (ray_deriv h 1 s).continuousAt
end Polar
end
end HeatKernel.ClassicalGroups
