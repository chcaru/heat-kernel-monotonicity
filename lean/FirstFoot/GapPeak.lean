/-
Sum the source comparisons at a maximum inversion.
-/
import FirstFoot.GapPeriod

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

variable {X Y F G : ℤ → ℝ} {i j : ℤ}

theorem peak (hx : StrictMono X) (hy : StrictMono Y) (hf : ForceLaw X F) (hg : ForceLaw Y G)
    (hij : i < j)
    (hm : ∀ k l, k ≤ l → step X Y k-step X Y l ≤ step X Y i-step X Y j) :
    0 ≤ step F G i-step F G j := by
  have hi (k : ℤ) (h : k ≤ j) : step X Y k ≤ step X Y i :=
    (sub_le_sub_iff_right _).mp (hm k j h)
  have hj (k : ℤ) (h : i ≤ k) : step X Y j ≤ step X Y k :=
    (sub_le_sub_iff_left _).mp (hm i k h)
  have hk (l : ℤ) : HasSum (kick X Y l) (step F G l) := (hg l).sub (hf l)
  refine sub_nonneg.mpr (hasSum_le (fun k => ?_) (hk j) (hk i))
  rcases lt_or_ge k i with h|h
  · exact before hx hy hij h (hi _ (h.trans hij).le) (hi _ le_rfl)
  rcases lt_or_ge j k with h'|h'
  · exact after hx hy hij h' (hj _ (hij.trans h').le) (hi _ le_rfl)
  · exact inside hx hy h h' (hi _ h') (hj _ h)

theorem finite_peak {n : ℕ} {p : ℤ × ℤ} {P : ℝ}
    (hx : StrictMono X) (hy : StrictMono Y) (hf : ForceLaw X F) (hg : ForceLaw Y G)
    (hn : 0 < n) (hp : 0 ≤ P) (ha : Affine n P (step X Y))
    (hi : p ∈ indices n) (hv : 0 < value (step X Y) p)
    (hm : ∀ q ∈ indices n, value (step X Y) q ≤ value (step X Y) p) :
    0 ≤ value (step F G) p := by
  have hj := (mem_Ico.mp (mem_product.mp hi).2).1
  have hl : p.1 < p.1+p.2 := by
    by_contra! h
    have he : p.2 = 0 := by omega
    simp [value,he] at hv
  exact peak hx hy hf hg hl fun i j h =>
    (ha.reduce hn hp h).trans (hm _ (member hn i j))

end GapOrder

end
end HeatKernel.FirstFoot
