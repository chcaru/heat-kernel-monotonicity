/-
Pair the bilateral series by distance in the labels. The first
pair can be retained in the singleton inequalities.
-/
import FirstFoot.SingletonFold

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {X H : ℤ → ℝ} {K : ℝ → ℝ} {i : ℤ}

def sideDiff (K : ℝ → ℝ) (X : ℤ → ℝ) (i : ℤ) (k : ℕ) :=
  K (X (i+k)-X i)-K (X i-X (i-k))

theorem Field.paired (h : Field K X H) (hk : Interaction K) (i : ℤ) :
    HasSum (sideDiff K X i) (H i) := by
  have hx : K 0 = 0 := by
    have h₀ := hk.odd 0
    rw [neg_zero] at h₀
    linarith only [h₀]
  have ht : HasSum (fun k : ℤ => K (X (i+k)-X i)) (H i) :=
    (Equiv.addLeft i).hasSum_iff.mpr (h i)
  have he := ht.nat_add_neg
  rw [add_zero, sub_self, hx, add_zero] at he
  refine he.congr_fun fun k => ?_
  rw [sideDiff, ← sub_eq_add_neg, ← neg_sub (X i) (X (i-k)), hk.odd, sub_eq_add_neg]

theorem LeftSite.pair (h : LeftSite X i) (hk : Interaction K) (hx : StrictMono X) (k : ℕ) :
    0 ≤ sideDiff K X i k := by
  by_cases h0 : k = 0
  · simp [h0,sideDiff]
  exact sub_nonneg.mpr (hk.anti (sub_pos.mpr (hx (by omega)))
    (sub_pos.mpr (hx (by omega))) (h k))

theorem LeftSite.bound (h : LeftSite X i) (hk : Interaction K)
    (hx : StrictMono X) (hf : Field K X H) :
    K (X (i+1)-X i) - K (X i-X (i-1)) ≤ H i := by
  have he : sideDiff K X i 1 ≤ H i := by
    refine hasSum_le ?_ (hasSum_ite_eq (1:ℕ) (sideDiff K X i 1)) (hf.paired hk i)
    intro k
    split_ifs with h₁
    · exact le_of_eq (by rw [h₁])
    · exact h.pair hk hx k
  simpa only [sideDiff, Nat.cast_one] using he

theorem LeftSite.nonneg (h : LeftSite X i) (hk : Interaction K)
    (hx : StrictMono X) (hf : Field K X H) : 0 ≤ H i :=
  (hf.paired hk i).nonneg (h.pair hk hx)

theorem RightSite.nonpos (h : RightSite X i) (hk : Interaction K)
    (hx : StrictMono X) (hf : Field K X H) : H i ≤ 0 := by
  refine (hf.paired hk i).nonpos fun k => ?_
  by_cases h0 : k = 0
  · simp [h0,sideDiff]
  exact sub_nonpos.mpr (hk.anti (sub_pos.mpr (hx (by omega)))
    (sub_pos.mpr (hx (by omega))) (h k))

namespace Motion

variable {n : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem left_force (ht : 0 < T) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    0 ≤ m.F T i :=
  (m.left_site ht hi hi').nonneg forceInteraction (m.row T ht).strict (m.field T ht)

theorem right_force (ht : 0 < T) (hi : (n:ℤ)-1 ≤ 2*i) (hi' : i < n) :
    m.F T i ≤ 0 :=
  (m.right_site ht hi hi').nonpos forceInteraction (m.row T ht).strict (m.field T ht)

end Motion

end
end HeatKernel.FirstFoot
