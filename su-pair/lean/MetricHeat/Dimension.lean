/-
Check the dimension without a chosen diagonal basis. The sum of
squared norms is the same for any two Parseval frames. On the
explicit frame the diagonal and off-diagonal sums are n-1 and n(n-1).
-/
import MetricHeat.Axes

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

def measureAlong (X : Mat n) : Mat n →ₗ[ℝ] ℝ where
  toFun Y := pairing X Y
  map_add' Y Z := by simp [pairing,mul_add,add_comm]
  map_smul' c Y := by rw [pairing_smul,pairing_symm]; rfl

theorem parseval {ι : Type} [Fintype ι] {Y : ι → Mat n} (h : Frame Y)
    {X : Mat n} (hX : Tangent X) :
    (∑ i, pairing X (Y i) ^ 2) = pairing X X := by
  have he := congrArg (measureAlong X) (h.reconstruct X hX)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [sq]
  exact he

theorem frame_totals {ι κ : Type} [Fintype ι] [Fintype κ]
    {Y : ι → Mat n} {Z : κ → Mat n} (hY : Frame Y) (hZ : Frame Z) :
    (∑ i, pairing (Y i) (Y i)) = ∑ j, pairing (Z j) (Z j) := by
  have hy (i) := parseval hZ (hY.tangent i)
  have hz (j) := parseval hY (hZ.tangent j)
  simp_rw [← hy,← hz]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (pairing_symm _ _)

theorem diagonal_size (i : Fin n) :
    pairing (generator (balanced i)) (generator (balanced i)) = 1 - 1/(n:ℝ) := by
  rw [(tangent_balanced i).pair_balanced i]
  simp [generator,balanced,Torus.unit,Complex.mul_im]
  field_simp

theorem norm_pair (i j : Fin n) :
    pairing (normalizedPair i j 1) (normalizedPair i j 1) +
    pairing (normalizedPair i j Complex.I) (normalizedPair i j Complex.I) =
      if i < j then 2 else 0 := by
  by_cases hij : i < j
  · have hh (c : ℂ) :
        pairing (normalizedPair i j c) (normalizedPair i j c) =
          pairing (rotation i j c) (rotation i j c) / 2 := by
      rw [normalizedPair,if_pos hij,pairing_smul,pairing_smul,← mul_assoc,← mul_inv,
        Real.mul_self_sqrt (by norm_num),div_eq_inv_mul]
    rw [if_pos hij,hh,hh,((tangent_rotate hij.ne 1).coordinate i j).1,
      ((tangent_rotate hij.ne Complex.I).coordinate i j).2]
    norm_num [rotation,off,Matrix.single_apply,hij.ne,hij.ne']
  simp [normalizedPair,hij,pairing]

theorem off_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then (2:ℝ) else 0) = (n:ℝ) * (n-1:ℝ) := by
  let A (i j : Fin n) : ℝ := if i < j then 2 else 0
  have he (i j : Fin n) : A i j + A j i = 2 - (if i = j then 2 else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [A,h,not_lt.mpr h.le,h.ne]
    · simp [A]
    simp [A,h,not_lt.mpr h.le,h.ne']
  have ht : (∑ i, ∑ j, A i j) + (∑ j, ∑ i, A i j) = n * ((n:ℝ)*2-2) := by
    simp only [← sum_add_distrib,he]
    simp [sum_sub_distrib,mul_sub]
  rw [sum_comm (f := fun j i => A i j)] at ht
  change (∑ i, ∑ j, A i j) = _
  linarith

theorem canonical_total (hn : 0 < n) :
    (∑ j, pairing (canonical n j) (canonical n j)) = (n:ℝ)^2-1 := by
  have he (i j : Fin n) : pairing (normalizedPair i j 1) (normalizedPair i j 1) +
      pairing (normalizedPair i j Complex.I) (normalizedPair i j Complex.I) =
      if i < j then 2 else 0 := norm_pair i j
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,canonical,
    diagonal_size,↓reduceIte,Bool.false_eq_true,he,off_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h0 : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem Axes.dimension (h : Axes B) (hn : 0 < n) : d = n^2-1 := by
  have he := (frame_totals h.toFrame (canonical_frame ⟨0,hn⟩)).trans (canonical_total hn)
  simp only [h.gram,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  have hh : (d:ℝ)+1 = (n:ℝ)^2 := by linarith
  have hd : d+1 = n^2 := by exact_mod_cast hh
  omega

theorem coordinates_exist (hn : 0 < n) : ∃ B : Fin (n^2-1) → Mat n, Axes B := by
  obtain ⟨d,B,h⟩ := axes_exist n
  rw [← h.dimension hn]
  exact ⟨B,h⟩

end
end HeatKernel.FirstFoot.MetricHeat
