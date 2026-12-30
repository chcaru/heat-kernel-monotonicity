/-
Each mixed root up to sign has a unique label with increasing indices.
-/
import PolarHeat.MixedEquality

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

abbrev MixedIndex (n : ℕ) := Fin (n+1) × Fin (n+1) × Bool
def labels (n : ℕ) := univ.filter (fun w : MixedIndex n => w.1 < w.2.1)
def frequency (r : ℝ) (f : Fin (n+1) → V) (w : MixedIndex n) :=
  if w.2.2 then plus r f w.1 w.2.1 else minus r f w.1 w.2.1

namespace Chart
variable (h : Chart r f)
include h

lemma frequency_entry {u : MixedIndex n} (hu : u ∈ labels n) (k) :
    ⟪frequency r f u,f k⟫ =
      if u.1 = k then 1 else if u.2.1 = k then (if u.2.2 then 1 else -1) else 0 := by
  have he := (mem_filter.mp hu).2.ne
  simp only [frequency,plus,minus]
  split_ifs <;> simp only [inner_add_left,inner_sub_left,h.dual] <;> split_ifs <;> grind

lemma first_entry {u : MixedIndex n} (hu : u ∈ labels n) :
    ⟪frequency r f u,f u.1⟫ = 1 := by rw [h.frequency_entry hu,if_pos rfl]

lemma second_entry {u : MixedIndex n} (hu : u ∈ labels n) :
    ⟪frequency r f u,f u.2.1⟫ = if u.2.2 then 1 else -1 := by
  rw [h.frequency_entry hu,if_neg (mem_filter.mp hu).2.ne,if_pos rfl]

lemma first_le {u : MixedIndex n} (hu : u ∈ labels n) (he : ⟪frequency r f u,f k⟫ ≠ 0) :
    u.1 ≤ k := by
  rw [h.frequency_entry hu] at he
  split at he
  next hz => exact hz.le
  split at he
  next hz => exact (mem_filter.mp hu).2.le.trans_eq hz
  contradiction

lemma labels_inj : Set.InjOn (frequency r f) ↑(labels n) := by
  intro u hu v hv e
  have he : u.1 = v.1 := le_antisymm
    (h.first_le hu (by rw [e,h.first_entry hv];norm_num))
    (h.first_le hv (by rw [← e,h.first_entry hu];norm_num))
  have ht := h.second_entry hu
  rw [e,h.frequency_entry hv,← he,if_neg (mem_filter.mp hu).2.ne] at ht
  refine Prod.ext he (Prod.ext ?_ ?_) <;> split_ifs at ht <;> grind

lemma no_negative (u) (hu : u ∈ labels n) (v) (hv : v ∈ labels n) :
    frequency r f u ≠ -frequency r f v := by
  intro e
  have e' : frequency r f v = -frequency r f u := by rw [e,neg_neg]
  have he : u.1 = v.1 := le_antisymm
    (h.first_le hu (by rw [e,inner_neg_left,h.first_entry hv];norm_num))
    (h.first_le hv (by rw [e',inner_neg_left,h.first_entry hu];norm_num))
  have ht := h.first_entry hu
  rw [e,inner_neg_left,he,h.first_entry hv] at ht
  norm_num at ht

end Chart

end
end PolarHeat.ClassicalType
