/-
All singleton comparisons. The nearest and farthest representatives
are selected by integer inequalities, including at half integers.
-/
import FirstFoot.Ordered
import FirstFoot.StrictCenters

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ} {a i j : ℤ}

theorem PeriodRow.center_range (hr : PeriodRow n T X) (hf : Folded n X a)
    (hi : a ≤ 2*i) (hi' : 2*i ≤ a+1)
    (hj : 2*j ≤ a+n) (hj' : a+n ≤ 2*j+1) :
    CenterRange X a i j := by
  intro k
  have hn := hr.degree
  let u := (k-i)%n+i
  have h₀ : i ≤ u := by
    have h := Int.emod_nonneg (k-i) (by omega : (n:ℤ) ≠ 0)
    dsimp [u]; omega
  have h₁ : u < i+n := by
    have h := Int.emod_lt_of_pos (k-i) (by omega : 0 < (n:ℤ))
    dsimp [u]; omega
  have he : pairCenter X a u = pairCenter X a k := by
    have hs := (Function.Periodic.zsmul (hr.center_shift a) (-((k-i)/n))) k
    rw [zsmul_eq_mul, Int.cast_id] at hs
    rw [show u = k + -((k-i)/n)*(n:ℤ) by dsimp [u]; rw [Int.emod_def]; ring]
    exact hs
  rw [← he,← hr.center_min a u]
  exact ⟨hf.ordered (by omega) (by omega) (by omega),
    hf.ordered (by omega) (by omega) (by omega)⟩

def LeftSite (X : ℤ → ℝ) (i : ℤ) : Prop :=
  ∀ k : ℤ, X (i+k) - X i ≤ X i - X (i-k)

def RightSite (X : ℤ → ℝ) (i : ℤ) : Prop :=
  ∀ k : ℤ, X i - X (i-k) ≤ X (i+k) - X i

namespace Motion

variable {edge : ℕ} (m : Motion n edge)

theorem left_site (ht : 0 < T) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    LeftSite (m.X T) i := by
  intro k
  have h := ((m.row T ht).center_range (m.folded (a := 2*i) (by omega) hi' ht)
    (i := i) (j := (2*i+n)/2) le_rfl (by omega) (by omega) (by omega) (i+k)).2
  unfold pairCenter at h
  rw [show 2*i-(i+k) = i-k by ring,show 2*i-i = i by ring] at h
  linarith only [h]

theorem right_site (ht : 0 < T) (hi : (n:ℤ)-1 ≤ 2*i) (hi' : i < n) :
    RightSite (m.X T) i := by
  intro k
  have hr := m.row T ht
  have h := (hr.center_range (m.folded (a := 2*i-n) (by omega) (by omega) ht)
    (i := (2*i-n+1)/2) (j := i) (by omega) (by omega) (by omega) (by omega) (i+k)).1
  unfold pairCenter at h
  rw [show 2*i-n-(i+k) = i-k-n by ring,show 2*i-n-i = i-n by ring] at h
  have hp (j : ℤ) : m.X T (j-n)+2*T = m.X T j := by
    simpa using (hr.shift (j-n)).symm
  linarith only [h,hp i,hp (i-k)]

end Motion

end
end HeatKernel.FirstFoot
