/-
The spectral sum at a fixed total frequency solves the classical
equation. All interchanges in this step are of absolutely converging
derivative series and finite sums.
-/
import MatrixHeat.Curve
import MatrixHeat.Eigen

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric
open Lattice (Fiber)

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem block_heat (hn : 0 < n) (h : ℤ) (b : Fin n) (ht : 0 < t) (g : SU n) :
    HasDerivAt (fun r => block hn h r g.val) (laplace b (block hn h t) g.val) t := by
  obtain ⟨hs,hd⟩ := block_time hn h ht g.val
  refine hd.hasDerivAt.congr_deriv (hs.unique ?_)
  rw [(canonical_frame b).laplace b (block_smooth hn h ht)]
  refine (hasSum_sum (s := univ) (fun i _ =>
    block_square hn h ht g.val (canonical n i))).congr_fun ?_
  intro m
  rw [← mul_sum,← (canonical_frame b).laplace b (chi_real_smooth hn m.val),chi_eigen]
  ring

theorem laplace_add (b : Fin n) {F G : Mat n → ℂ} (hf : ContDiff ℝ 2 F)
    (hg : ContDiff ℝ 2 G) (M : Mat n) :
    laplace b (fun N => F N + G N) M = laplace b F M + laplace b G M := by
  simpa only [one_mul] using laplace_lin b hf hg 1 M

theorem laplace_zero (b : Fin n) (M : Mat n) :
    laplace b (fun _ => 0) M = 0 := by
  have hh := laplace_add b (F := fun _ => 0) (G := fun _ => 0) contDiff_const contDiff_const M
  simpa using hh.symm

theorem laplace_mul (b : Fin n) (c : ℂ) {G : Mat n → ℂ} (hg : ContDiff ℝ 2 G) (M : Mat n) :
    laplace b (fun N => c * G N) M = c * laplace b G M := by
  simpa only [zero_add,laplace_zero] using
    laplace_lin b (G := fun _ => 0) contDiff_const hg c M

theorem laplace_sum (b : Fin n) {ι : Type} (s : Finset ι) {G : ι → Mat n → ℂ}
    (hg : ∀ i, ContDiff ℝ 2 (G i)) (M : Mat n) :
    laplace b (fun N => ∑ i ∈ s, G i N) M = ∑ i ∈ s, laplace b (G i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,laplace_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [laplace_add b (hg i) (ContDiff.sum (fun j _ => hg j)),ih]

theorem field_heat (hn : 0 < n) (b : Fin n) (ht : 0 < t) (g : SU n) :
    HasDerivAt (fun r => field hn r g.val) (laplace b (field hn t) g.val) t := by
  have he (r : ℝ) : field hn r = fun M =>
      (n.factorial:ℂ)⁻¹ * ∑ i : Fin n, block hn i.val r M := by
    funext M
    rw [field,kernel,div_eq_inv_mul]
    rfl
  simp only [he]
  have hs (i : Fin n) : ContDiff ℝ 2 (block hn i.val t) := block_smooth _ _ ht
  rw [laplace_mul b _ (ContDiff.sum fun i _ => hs i),laplace_sum b _ hs]
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    block_heat hn (i:Fin n).val b ht g)).const_mul _

end
end HeatKernel.FirstFoot.MatrixHeat
