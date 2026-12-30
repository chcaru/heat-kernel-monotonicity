/-
The sorted top-sum inequalities, including equality on walls.
-/
import PolarHeat.CyclicCell

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

lemma top_sum {f : Fin n → ℝ} (hf : Antitone f) (s : Finset (Fin n)) (b : Fin n)
    (h : b.val = s.card) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ Iio b, f i := by
  let g i := f i - f b
  have he (i : Fin n) : (if i ∈ s then g i else 0) ≤ (if i ∈ Iio b then g i else 0) := by
    by_cases hi : i ∈ Iio b
    · rw [if_pos hi]
      split
      · exact le_rfl
      exact sub_nonneg.mpr (hf (mem_Iio.mp hi).le)
    rw [if_neg hi]
    split
    · exact sub_nonpos.mpr (hf (le_of_not_gt (mt mem_Iio.mpr hi)))
    exact le_rfl
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  simpa only [sum_ite_mem,univ_inter,g,sum_sub_distrib,sum_const,Fin.card_Iio,h,
    sub_le_sub_iff_right] using ht

namespace Frame
variable (h : Frame r e)
include h

theorem sorted_cell [NeZero n] (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hx : Antitone (atIndex r e x)) :
    InCell L x ↔ atIndex r e x ⊥ - atIndex r e x ⊤ ≤ 1 ∧
      ∀ b : Fin n, 0 < b.val → n / index e L ∣ b.val →
        (∑ i ∈ Iio b, atIndex r e x i) ≤ (b.val:ℝ)*(n-b.val)/(2*n) := by
  rw [h.cell_iff_subsets lo hi]
  simp only [diff]
  constructor
  · rintro ⟨hw,hv⟩
    refine ⟨hw _ _,fun b hb hd => ?_⟩
    simpa using hv (Iio b) (by simpa) (by simp) (by simpa)
  rintro ⟨hw,hv⟩
  refine ⟨fun i j => (sub_le_sub (hx bot_le) (hx le_top)).trans hw,fun s hp hn hd => ?_⟩
  exact (top_sum hx s ⟨s.card,hn⟩ rfl).trans (hv _ hp hd)

end Frame
end
end PolarHeat.TypeA
