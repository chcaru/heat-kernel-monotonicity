/-
The simultaneous signs of the site and nearest-neighbor midpoint accelerations.
-/
import FirstFoot.AxisStrict
import FirstFoot.Residual

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {a i j : ℤ} {T : ℝ}

theorem inner_positive (ht : 0 < T) (ha : -1 ≤ a) (hu : a ≤ n-2)
    (hi : i = (a+1)/2) : 0 < pairCenter (m.F T) a i :=
  (m.fold_accel ht ha hu hi rfl).2

theorem inner_negative (ht : 0 < T) (ha : (n:ℤ)-1 ≤ a) (hu : a ≤ 2*n-2)
    (hi : i = (a+1)/2) : pairCenter (m.F T) a i < 0 := by
  have he := (m.fold_accel ht (a := a-n) (j := a-i) (by omega) (by omega) rfl (by omega)).1
  have hp := (m.field T ht).periodic (m.row T ht) (i-n)
  rw [sub_add_cancel] at hp
  rw [pairCenter,hp,add_comm]
  rw [pairCenter,show a-(n:ℤ)-(a-i)=i-n by ring] at he
  exact he

theorem site_sign (ht : 0 < T) (hi : 0 ≤ i) (hi' : i < n) :
    (0 < m.F T i ↔ 2*i ≤ n-2) ∧ (m.F T i < 0 ↔ (n:ℤ)-1 ≤ 2*i) := by
  by_cases h : 2*i ≤ n-2
  · have hp := m.inner_positive ht (by omega) h (i := i) (by omega)
    rw [pairCenter,show 2*i-i=i by ring] at hp
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) (by omega)⟩
  have hn := m.inner_negative ht (a := 2*i) (i := i) (by omega) (by omega) (by omega)
  rw [pairCenter,show 2*i-i=i by ring] at hn
  exact ⟨iff_of_false (by linarith) h,iff_of_true (by linarith) (by omega)⟩

end Motion

end
end HeatKernel.FirstFoot
