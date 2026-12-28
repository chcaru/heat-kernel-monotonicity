/-
Transferring Haar integrals through the eigenbasis. Constant functions
fix the normalization. The test family contains all Schur polynomials.
-/
import ClassicalGroups.SchurPowers

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

open MeasureTheory

structure Match (f : Coord M.r → ℝ) : Prop where
  angular : Continuous f
  group_cont : Continuous (M.value f)
  mean : (∫ P, M.value f P ∂probability M.T) = M.G.weyl f

variable {M} {f g : Coord M.r → ℝ}

theorem Match.smul (hf : M.Match f) (c : ℝ) : M.Match (fun y => c * f y) := by
  refine ⟨continuous_const.mul hf.angular,continuous_const.mul hf.group_cont,?_⟩
  rw [weyl_smul,← hf.mean,← integral_const_mul]
  rfl

theorem Match.unsmul {c : ℝ} (hc : c ≠ 0) (hf : M.Match (fun y => c * f y)) : M.Match f := by
  simpa [hc] using hf.smul c⁻¹

theorem sample_finite (G : Family) {r : ℕ} {f : Coord r → ℝ} (hf : Continuous f) :
    Integrable (fun u => G.density u * (delta (folded u)^2 * f (folded u))) (cubeMeasure r) :=
  integrable_cube (by fun_prop)

theorem Match.add (hf : M.Match f) (hg : M.Match g) : M.Match (fun y => f y + g y) := by
  refine ⟨hf.angular.add hg.angular,hf.group_cont.add hg.group_cont,?_⟩
  change (∫ P, M.value f P + M.value g P ∂probability M.T) = _
  rw [integral_add (integrable_prob hf.group_cont) (integrable_prob hg.group_cont),hf.mean,hg.mean]
  simp only [weyl,sample,mul_add,integral_add (sample_finite _ hf.angular) (sample_finite _ hg.angular),
    add_div]

theorem match_const (M : Model E) (c : ℝ) : M.Match (fun _ => c) := by
  have hh : M.Match (fun _ => 1) := by
    refine ⟨continuous_const,continuous_const,?_⟩
    simp [value,M.G.weyl_one]
  simpa using hh.smul c

theorem match_sum {ι : Type} (s : Finset ι) (f : ι → Coord M.r → ℝ)
    (hf : ∀ i ∈ s, M.Match (f i)) : M.Match (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using match_const M 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

variable (M)

theorem match_character (K : Fin M.r → ℕ) : M.Match (M.G.character K) := by
  by_cases hk : M.G.eigen K = 0
  · obtain ⟨c,hc⟩ := M.G.trivial_character hk
    rw [hc]
    exact M.match_const _
  have h := M.profile_regular (character_profile M.G K)
  refine ⟨M.G.character_cont K,h.cont,?_⟩
  obtain ⟨d,X,hX⟩ := M.T.axes
  have he := hX.mean_zero h
  simp_rw [M.character_lap hX K] at he
  rw [integral_const_mul] at he
  rw [M.G.character_mean hk]
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hk)

theorem match_schur (K : Fin M.r → ℕ) : M.Match (schur K) := by
  apply Match.unsmul (prod_pos (s := univ) fun i _ => M.G.scale_pos (K i)).ne'
  simp_rw [M.G.schur_expansion K]
  exact match_sum _ _ fun i _ => (M.match_character i).smul _
end Model

end Polar
end
end HeatKernel.ClassicalGroups
