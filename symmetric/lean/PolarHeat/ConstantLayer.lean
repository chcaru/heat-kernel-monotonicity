/-
The zero-frequency level is constant and is the uniform large-time limit.
-/
import PolarHeat.UniformHeatTail

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

omit [InnerProductSpace ℝ V] in
lemma zero_frequency {i : ι} (h : D.rate i = 0) : D.freq i = 0 := by
  have he := D.energy i
  rw [h] at he
  exact norm_le_zero_iff.mp (by nlinarith)

lemma zero_layer (x : V) : D.layer 0 x = D.layer 0 0 := by
  refine sum_congr rfl fun i hi => ?_
  simp only [mode,D.zero_frequency ((D.indices_iff _).mp hi),inner_zero_left]

lemma retained_zero (t : ℝ) : D.retained 0 t = D.layer 0 := by
  have h : D.low 0 = D.indices 0 := by
    ext i
    rw [D.indices_iff,low,Set.Finite.mem_toFinset]
    exact ⟨fun h => le_antisymm h (D.nonneg i),fun h => h.le⟩
  funext x
  rw [retained,h,layer]
  refine sum_congr rfl fun i hi => ?_
  simp [(D.indices_iff _).mp hi]

variable [FiniteDimensional ℝ V]

lemma uniform_zero (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, |D.profile t x - D.layer 0 0| < ε := by
  filter_upwards [D.uniform_tail 0 ε hε] with t ht
  intro x
  have h := ht.2 x
  rw [zero_mul,exp_zero,one_mul,D.retained_zero,Pi.sub_apply,D.zero_layer] at h
  exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) h

end
end PolarHeat.Spectrum
