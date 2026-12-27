/-
The two parity factors agree. Cancelling them identifies the
wrapped sum on the whole open edge with the raw coefficient profile.
-/
import FirstFoot.CentralTurns
import FirstFoot.IntegerProfile

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

open SignedChange

theorem parity (m : ℕ) (j : ℤ) : ((-1:ℝ)^j)^m = Gaussian.wave m j := by
  have he : (-1:ℝ)^j = (-1:ℝ)^j.natAbs := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 j with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,zpow_neg,← inv_zpow,inv_neg,inv_one]
  rw [he,← pow_mul,mul_comm,Gaussian.wave]

theorem normal_turns (m : ℕ) (j : ℤ) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    Lattice.normal (turns m j D) =
      Gaussian.wave m j * sin (π*D)^m * Lattice.constant m := by
  rw [turns,normal_fresh _ _ (no_wall m j hD),normal_const]
  simp only [sub_neg_eq_add,sub_add_cancel,prod_const,card_univ,Fintype.card_fin]
  rw [mul_add,mul_comm π (j:ℝ),sin_add_int_mul_pi,mul_pow,parity]

theorem evaluation (m : ℕ) (D T x : ℝ) :
    (moments m (pattern m) (single m D) T x).det = (bank m m D 1).eval T x := by
  have he : moments m (pattern m) (single m D) T x =
      Matrix.of ((bank m m D 1).p T x ∘ consecutive (m+1)) := by
    ext i l
    cases l using Fin.cases <;> simp [moments,pattern,single,bank,prepend,common]
  rw [he]
  rfl

theorem expansion (m : ℕ) (j : ℤ) (D : ℝ) (ht : 0 < T) :
    Expansion m (pattern m) T (Lattice.recenter (turns m j D) (shifts m j) (center m j D))
      (Edge.coeff m T D) := by
  intro x
  have hs : ∑ i, single m D i = D := by simp [single,Fin.sum_univ_succ]
  rw [centered,hs,evaluation]
  exact Edge.coeff_spec m ht D x

theorem numerator (m : ℕ) (j : ℤ) (D : ℝ) (ht : 0 < T) :
    level (pattern m) T (turns m j D) 0 =
      Gaussian.wave m j * exp (T*(j+D:ℝ)^2/(m+1)) * Edge.coeff m T D j := by
  rw [level_zero ht (trace m j D) (complete m j D) (expansion m j D ht),sum_shifts]
  rw [show (↑(m+1:ℕ):ℝ)*(T*center m j D^2) = T*(j+D:ℝ)^2/(m+1) by
    rw [Nat.cast_succ,center]; field_simp]

theorem wrapped (m : ℕ) (j : ℤ) (hD : D ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < T) :
    wrap T (turns m j D) = rawZ m j T D / Lattice.constant m := by
  have hw : Gaussian.wave m j ≠ 0 := by rw [Gaussian.wave]; positivity
  rw [wrap,orders_turns m j hD,numerator m j D ht,normal_turns m j hD,rawZ,
    mul_assoc,mul_assoc (Gaussian.wave m j),mul_div_mul_left _ _ hw,div_mul_eq_div_div]

end
end HeatKernel.FirstFoot.Central
