/-
Expand the transformed determinant by absolute summation in each
column. This version is over the complex numbers.
-/
import FirstFoot.DualDet
import FirstFoot.LatWrap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians
open Lattice (moments orders)
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

theorem independent {f : Fin n → ℤ → ℂ} {a : Fin n → ℂ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun v : Fin n → ℤ => ∏ i, f i (v i)) (∏ i, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (f := fun i => f i.succ) (a := fun i => a i.succ) fun i => h i.succ
    have hs := h0.summable.norm.mul_of_nonneg h1.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [← (Fin.consEquiv (n := n) (fun _ => ℤ)).hasSum_iff,Fin.prod_univ_succ a]
    refine (h0.mul h1 ?_).congr_fun ?_
    · apply Summable.of_norm
      simp only [norm_mul]
      exact hs
    · intro p
      simp [Fin.prod_univ_succ,Fin.consEquiv]

theorem expand {A : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → Fin n → ℤ → ℂ}
    (h : ∀ i j, HasSum (a i j) (A i j)) :
    HasSum (fun v : Fin n → ℤ => (Matrix.of fun i j => a i j (v j)).det) A.det := by
  let g (p : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :=
    ((Equiv.Perm.sign p:ℤ):ℂ) * ∏ i, a (p i) i (v i)
  let f (p : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign p:ℤ):ℂ) * ∏ i, A (p i) i
  have hp (p : Equiv.Perm (Fin n)) : HasSum (g p) (f p) :=
    (independent (f := fun i => a (p i) i) (a := fun i => A (p i) i)
      fun i => h (p i) i).mul_left _
  rw [Matrix.det_apply']
  refine (hasSum_sum (s := univ) (f := g) (a := f) fun p _ => hp p).congr_fun ?_
  intro v
  rw [Matrix.det_apply']
  rfl

open DualHeat

theorem untwisted_column (r : ℕ) (ht : 0 < T) (y v : ℝ) (i : Fin n) :
    ∑ j, tri n T v i j * (column 0 y T (2*T*v) r (consecutive n j):ℂ) =
      dual 0 r (consecutive n i) y T v := by
  let g (k : ℕ) := change T v (consecutive n i) k * column 0 y T (2*T*v) r k
  change ∑ j, g (consecutive n j) = _
  rw [reverse_sum_c,relation _ _ _ ht]
  symm
  apply sum_subset (range_mono (by unfold consecutive; omega))
  intro j _ hj
  rw [mem_range] at hj
  simp [change,Nat.choose_eq_zero_of_lt (show consecutive n i < j by omega)]

def transformed (T : ℝ) (u : Vec n) (v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dual 0 (orders u j) (consecutive n i) (u j) T v

theorem transformed_det (ht : 0 < T) (u : Vec n) (v : ℝ) :
    (transformed T u v).det = (DualHeat.scale n T v : ℂ) *
      ((moments 0 (orders u) u T (2*T*v)).det:ℂ) := by
  have he : transformed T u v = tri n T v *
      Complex.ofRealHom.mapMatrix (moments 0 (orders u) u T (2*T*v)) := by
    ext i j
    rw [Matrix.mul_apply,transformed,Matrix.of_apply]
    exact (untwisted_column (orders u j) ht (u j) v i).symm
  rw [he,Matrix.det_mul,← RingHom.map_det,tri_det]
  rfl

end
end HeatKernel.FirstFoot.Weyl
