/-
The polar Hilbert space is the completion of the continuous invariant functions in the Jacobian norm.
-/
import PolarHeat.JacobianEmbedding

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

lemma lift_dist (R : ι → Factor V) (n : ι → ℕ) (hf : Continuous F) (hg : Continuous G)
    (h : ∀ x, ‖F x - G x‖ ≤ t) : dist (b.lift R n F hf) (b.lift R n G hg) ≤ t := by
  rw [dist_eq_norm]
  have ht := (norm_nonneg _).trans (h 0)
  have hu : (measureUnivNNReal μ:ℝ) ^ ((2:ENNReal).toReal)⁻¹ * t = t := by
    simp [measureUnivNNReal]
  refine le_trans (Lp.norm_le_of_ae_bound ht ?_) hu.le
  filter_upwards [b.lifted R n hf,b.lifted R n hg,
    Lp.coeFn_sub (b.lift R n F hf) (b.lift R n G hg)] with x ha hb hc
  rw [hc,Pi.sub_apply,ha,hb,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr ?_)) (h x)
  exact prod_le_one (fun _ _ => pow_nonneg (abs_nonneg _) _)
    (fun _ _ => pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))

end Average

/-- Continuous functions on the period torus invariant under the reflection group. -/
def continuousInvariant (L : Submodule ℤ V) (R : ι → Factor V) :
    Submodule ℂ (V → ℂ) where
  carrier := {F | Continuous F ∧ (∀ x z, z ∈ L → F (x-z) = F x) ∧
    ∀ k : group R, ∀ x, F (k.val x) = F x}
  zero_mem' := ⟨continuous_const,fun _ _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hf,hp,hi⟩ ⟨hg,hq,hj⟩
    exact ⟨hf.add hg,fun x z hz => by simp [hp x z hz,hq x z hz],
      fun k x => by simp [hi k x,hj k x]⟩
  smul_mem' := by
    rintro c F ⟨hf,hp,hi⟩
    exact ⟨continuous_const.smul hf,fun x z hz => by simp [hp x z hz],
      fun k x => by simp [hi k x]⟩

namespace Average
variable (b : Average L μ K)

/-- Completion of the invariant continuous functions in the Jacobian norm. -/
def hilbert (R : ι → Factor V) (n : ι → ℕ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (LinearMap.range (b.embed R n (continuousInvariant L R) (fun _ h => h.1))).topologicalClosure

end Average

end
end PolarHeat.Harmonic
