/-
Normalize a sum of two equal active branches and negligible sheets through the bounded term.
-/
import PolarHeat.BisectorDecay

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

set_option maxHeartbeats 500000 in
lemma ratio {u v : ℝ → ℝ}
    (hA : A ≠ 0) (hf : Tendsto (fun t => weight t * f t) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hg : Tendsto (fun t => g t / f t + B/t) (𝓝[>] (0:ℝ)) (𝓝 r))
    (ha : Tendsto (fun t => weight t * a t / t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb : Tendsto (fun t => weight t * b t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hu : ∀ t, 0 < t → u t = f t + f t + a t)
    (hv : ∀ t, 0 < t → v t = g t + g t + b t) :
    Tendsto (fun t => v t / u t + B/t) (𝓝[>] (0:ℝ)) (𝓝 r) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hd : Tendsto (fun t => weight t * u t) (𝓝[>] (0:ℝ)) (𝓝 (A+A)) := by
    have h := (hf.add hf).add (ha.mul ht)
    rw [zero_mul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hp
    rw [hu _ hp,id,div_mul_cancel₀ _ (ne_of_gt (show 0 < t from hp))]
    ring
  have hn : A+A ≠ 0 := by simpa [two_mul] using mul_ne_zero two_ne_zero hA
  have h := ((((hf.add hf).mul hg).add hb).add (ha.mul_const B)).div hd hn
  rw [zero_mul,add_zero,add_zero,mul_div_cancel_left₀ _ hn] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hd.eventually_ne hn,hf.eventually_ne hA] with t ht hu' hf'
  have h₁ := left_ne_zero_of_mul hu'
  have h₂ := right_ne_zero_of_mul hu'
  have h₃ := right_ne_zero_of_mul hf'
  have ht' : 0 < t := ht
  simp only [Pi.div_apply]
  field_simp
  rw [hu _ ht,hv _ ht]
  ring

end Bisector
end
end PolarHeat
