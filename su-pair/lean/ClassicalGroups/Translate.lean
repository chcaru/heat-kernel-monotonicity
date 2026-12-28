/-
Continuity in the angles, and translation covariance of the spatial
operator. The pole is arbitrary.
-/
import ClassicalGroups.LiftGroup

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open InnerProductSpace

variable {T : Anti E} {r e : ℕ}

omit [FiniteDimensional ℂ E] in
theorem rep_rotation (b : Frame T r e) (θ : Coord r) :
    rep (b.rotate θ) = ∑ i, cis (doubled e θ i) • rankOne ℂ (b.b i) (b.b i) := by
  conv_lhs => rw [← rank_sum (rep (b.rotate θ)) b.b]
  refine sum_congr rfl fun i _ => ?_
  rw [rep_apply,b.rotate_apply]
  ext x
  rw [rankOne_apply,_root_.smul_apply,rankOne_apply,smul_comm]

omit [FiniteDimensional ℂ E] in
theorem doubled_linear (e : ℕ) (i : Axis r e) :
    ContDiff ℝ 2 (fun θ => doubled e θ i) := by
  rcases i with (i|i)|i <;> simp only [doubled,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

omit [FiniteDimensional ℂ E] in
theorem rotation_smooth (b : Frame T r e) : ContDiff ℝ 2 (rep ∘ b.rotate) := by
  simp only [Function.comp_def,rep_rotation]
  refine ContDiff.sum fun i _ => ?_
  have h : ContDiff ℝ 2 cis := by
    have hc : ContDiff ℝ 2 Complex.ofReal := Complex.ofRealCLM.contDiff
    unfold cis
    fun_prop
  exact (h.comp (doubled_linear e i)).smul (contDiff_const (c := rankOne ℂ (b.b i) (b.b i)))

omit [FiniteDimensional ℂ E] in
@[fun_prop] theorem rotation_cont (b : Frame T r e) : Continuous b.rotate :=
  rep_embedding.isInducing.continuous_iff.mpr (rotation_smooth b).continuous

variable {f : group T → ℝ}

omit [FiniteDimensional ℂ E] in
theorem Regular.translate (hf : Regular 2 f) (P : group T) : Regular 2 (fun Q => f (P * Q)) := by
  obtain ⟨F,hF,e⟩ := hf
  exact ⟨fun A => F (rep P * A),hF.comp (contDiff_const.mul contDiff_id),fun Q => e (P * Q)⟩

theorem along_translate {Y : Op E} (h : Y ∈ T.lie) (P Q : group T) :
    along h (fun R => f (P * R)) Q = along h f (P * Q) := by simp only [along,mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E}

theorem Axes.translate (h : Axes T X) (P Q : group T) :
    h.laplacian (fun R => f (P * R)) Q = h.laplacian f (P * Q) := by
  simp only [laplacian,along,mul_assoc]
end Polar
end
end HeatKernel.ClassicalGroups
