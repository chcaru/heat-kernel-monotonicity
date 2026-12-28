/-
Evolving the Riesz representatives of evaluation on the nested polynomial spaces.
-/
import SpinCover.SpinSmoothing

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def riesz (n m : ℕ) : Level n m →ₗ[ℝ] Module.Dual ℝ (Level n m) :=
  pairing.compl₁₂ (tower n m).subtype (tower n m).subtype

theorem all_duals : Function.Surjective (riesz n m) := by
  rw [← LinearMap.range_eq_top,← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro l hl
  obtain ⟨f,rfl⟩ := (Module.evalEquiv ℝ _).surjective l
  have hh : energy f.val = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hl _ (LinearMap.mem_range_self (riesz n m) f)
  have hf : f = 0 := Subtype.ext (energy_zero hh)
  rw [hf,map_zero]
  exact Submodule.zero_mem _

structure Samples (a : Frame n) where
  U : ℕ → ℝ → Space n
  flow : ∀ m, Flow a m (U m)
  sample : ∀ m, ∀ f ∈ tower n m, pairing (U m 0) f = f 1

theorem sample_exists (a : Frame n) : Nonempty (Samples a) := by
  have hall (m : ℕ) : ∃ u : ℝ → Space n, Flow a m u ∧
      ∀ f ∈ tower n m, pairing (u 0) f = f 1 := by
    obtain ⟨p,hp⟩ := all_duals (atPoint m (1:GroupEl n))
    obtain ⟨v,hv,h0⟩ := flow_exists a p.property
    refine ⟨v,hv,fun f hf => ?_⟩
    rw [h0]
    exact DFunLike.congr_fun hp ⟨f,hf⟩
  choose u hu hh using hall
  exact ⟨u,hu,hh⟩

namespace Samples
variable (A : Samples a)

theorem integrates (p : Flow a m v) (hm : m ≤ k) (ht : 0 < t) :
    pairing (A.U k t) (v 0) = v t 1 := by
  have h := (A.flow k).solution.dual p.solution (A.flow k).starts p.starts ht
  rw [pair_symm (v 0),← h,A.sample k _ (tower_mono n hm (p.mem t))]

theorem consistent (hm : m ≤ k) (hf : f ∈ tower n m) (ht : 0 < t) :
    pairing (A.U k t) f = pairing (A.U m t) f := by
  obtain ⟨v,hv,rfl⟩ := flow_exists a hf
  rw [A.integrates hv hm ht,A.integrates hv le_rfl ht]

theorem orthogonal (hm : m ≤ k) (ht : 0 < t) :
    energy (A.U k t - A.U m t) = energy (A.U k t) - energy (A.U m t) := by
  rw [energy_difference,A.consistent hm ((A.flow m).mem _) ht]
  unfold energy
  ring

theorem bound (hn : 2 ≤ n) (he : Even n) (m : ℕ) (ht : 0 < t) :
    energy (A.U m t) ≤ major hn t := by
  obtain ⟨v,hv,h0⟩ := flow_exists a ((A.flow m).mem t)
  have hh := A.integrates hv le_rfl ht
  rw [h0] at hh
  have hu := hv.smooth_at hn he ht 1
  rw [← hh,h0] at hu
  change energy (A.U m t)^2 ≤ major hn t * energy (A.U m t) at hu
  rcases (energy_nonneg (A.U m t)).eq_or_lt with h|h
  · exact h.ge.trans (major_nn ..)
  apply le_of_mul_le_mul_right _ h
  rwa [← sq]

end Samples
end
end HeatKernel.Spin
