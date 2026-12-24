/-
A one-period list of zeros extends to an ordered lift.
-/
import FirstFoot.ZeroOrigin

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ}

theorem all_indices {p : ℤ → Prop} (hn : 0 < n)
    (h : ∀ i, p (i+n) ↔ p i) (hp : ∀ j : ℕ, j < n → p j) (i : ℤ) : p i := by
  have he := (show Function.Periodic p (n:ℤ) from fun i => propext (h i)).zsmul (i/n) (i%n)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm (i/(n:ℤ)),
    show i % (n:ℤ)+n*(i/n) = i by rw [Int.emod_def]; ring] at he
  rw [he]
  have hi := Int.emod_nonneg i (show (n:ℤ) ≠ 0 by omega)
  simpa only [Int.toNat_of_nonneg hi] using hp (i%n).toNat
    ((Int.toNat_lt hi).mpr (Int.emod_lt_of_pos i (by omega)))

def extend (n : ℕ) (T : ℝ) (u : ℕ → ℝ) (i : ℤ) :=
  u (i%n).toNat + 2*T*((i/n:ℤ):ℝ)

theorem extend_shift (hn : 0 < n) (u : ℕ → ℝ) (i : ℤ) :
    extend n T u (i+n) = extend n T u i + 2*T := by
  have hn' : (n:ℤ) ≠ 0 := by omega
  unfold extend
  rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod,
    Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hn',Int.cast_add,Int.cast_one]
  ring

theorem extend_first (u : ℕ → ℝ) {j : ℕ} (hj : j < n) : extend n T u j = u j := by
  have he : (j:ℤ) < n := by omega
  simp [extend,Int.emod_eq_of_lt (by omega : 0 ≤ (j:ℤ)) he,
    Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (j:ℤ)) he]

theorem extend_ordered {u : ℕ → ℝ} (hn : 0 < n)
    (hs : ∀ i, i+1 < n → u i < u (i+1)) (hw : u (n-1) < u 0 + 2*T) :
    OrderedLift n T (extend n T u) := by
  refine ⟨strictMono_int_of_lt_succ (all_indices (p := fun i =>
    extend n T u i < extend n T u (i+1)) hn ?_ ?_),extend_shift hn u⟩
  · intro i
    rw [show i+n+1 = i+1+n by omega,extend_shift hn,extend_shift hn,add_lt_add_iff_right]
  intro i hi
  rw [extend_first _ hi]
  by_cases h : i+1 < n
  · rw [← Nat.cast_succ,extend_first _ h]
    exact hs i h
  rw [show (i:ℤ)+1 = (↑(0:ℕ):ℤ)+n by omega,extend_shift hn,extend_first _ hn,
    show i = n-1 by omega]
  exact hw

end ThetaRows

end
end HeatKernel.FirstFoot
