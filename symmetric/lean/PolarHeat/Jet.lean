/-
The directional jet of a single Gaussian. Use inverse heat time s.
In a fixed orthonormal frame the spatial trace identity is exact.
-/
import PolarHeat.Theta
import PolarHeat.Maximum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def A (s : ℝ) (v w : V) : ℝ := -⟪w,v⟫ * bell s w

def B (s : ℝ) (v u w : V) : ℝ :=
  (-⟪u,v⟫ + 2 * s * ⟪w,v⟫ * ⟪w,u⟫) * bell s w

def C (s : ℝ) (v u w : V) : ℝ :=
  (4 * s * ⟪u,v⟫ * ⟪w,u⟫ + 2 * s * ⟪w,v⟫ * ‖u‖ ^ 2 -
    4 * s ^ 2 * ⟪w,v⟫ * ⟪w,u⟫ ^ 2) * bell s w

def T (s : ℝ) (v w : V) : ℝ := ⟪w,v⟫ * ‖w‖ ^ 2 * bell s w

omit [FiniteDimensional ℝ V] in
lemma time (s : ℝ) (v w : V) :
    HasDerivAt (fun t => A t v w) (T s v w) s := by
  have he := (((hasDerivAt_id' s).neg.mul_const (‖w‖ ^ 2)).exp).const_mul (-⟪w,v⟫)
  convert! he using 1
  simp only [T, bell, Pi.neg_apply]
  ring

lemma bell_line (s : ℝ) (w u : V) (t : ℝ) :
    HasDerivAt (fun z : ℝ => bell s (w + z • u))
      (-2 * s * ⟪w + t • u, u⟫ * bell s (w + t • u)) t := by
  have he := (bell_deriv s 0 (w + t • u)).comp_hasDerivAt t
    (((hasDerivAt_id' t).smul_const u).const_add w)
  simp only [Function.comp_def, sub_zero, dbell, one_smul,
    smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] at he
  convert! he using 1
  ring

omit [FiniteDimensional ℝ V] in
lemma inner_line (w u v : V) (t : ℝ) :
    HasDerivAt (fun z : ℝ => ⟪w + z • u, v⟫) ⟪u,v⟫ t := by
  simp only [inner_add_left, real_inner_smul_left]
  simpa using (((hasDerivAt_id' t).mul_const ⟪u,v⟫).const_add ⟪w,v⟫)

lemma first (s : ℝ) (v u w : V) (t : ℝ) :
    HasDerivAt (fun z : ℝ => A s v (w + z • u)) (B s v u (w + t • u)) t := by
  convert! ((inner_line w u v t).neg.mul (bell_line s w u t)) using 1
  simp only [B, Pi.neg_apply]
  ring

lemma second (s : ℝ) (v u w : V) (t : ℝ) :
    HasDerivAt (fun z : ℝ => B s v u (w + z • u)) (C s v u (w + t • u)) t := by
  have he := ((((inner_line w u v t).const_mul (2 * s)).mul (inner_line w u u t)).const_add
    (-⟪u,v⟫)).mul (bell_line s w u t)
  convert! he using 1
  rw [real_inner_self_eq_norm_sq]
  simp only [C, Pi.mul_apply]
  ring


omit [FiniteDimensional ℝ V] in
lemma trace {ι : Type} [Fintype ι] (s : ℝ) (v w : V) (E : OrthonormalBasis ι ℝ V) :
    (∑ i, C s v (E i) w) + 4 * s ^ 2 * T s v w =
      -(2 * (Fintype.card ι : ℝ) + 4) * s * A s v w := by
  have h1 (i) : C s v (E i) w =
      ((4 * s * bell s w) * (⟪w,E i⟫ * ⟪E i,v⟫) + (2 * s * ⟪w,v⟫ * bell s w)) -
        (4 * s ^ 2 * ⟪w,v⟫ * bell s w) * (⟪w,E i⟫ * ⟪E i,w⟫) := by
    rw [C, E.orthonormal.1 i, real_inner_comm (E i) w]
    ring
  simp_rw [h1]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, E.sum_inner_mul_inner,
    E.sum_inner_mul_inner, real_inner_self_eq_norm_sq, nsmul_eq_mul, card_univ, T, A]
  ring
end
end PolarHeat.Gaussian
