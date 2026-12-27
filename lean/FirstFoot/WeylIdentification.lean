/-
A continuous class function is determined on the entire matrix
group by the character moments in torus coordinates.
-/
import FirstFoot.WeylClass

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory Turns

def momentOf (b : Fin n) (p : Fin n → ℤ) (F : SU n → ℝ) : ℂ :=
  (∫ x, (F (groupPoint b x):ℂ) * conj (character (chart b x) p) *
    (‖delta (chart b x)‖^2:ℝ) ∂cube n) / (n.factorial:ℂ)

def restrictClass (b : Fin n) (F : SU n → ℝ) (u : Vec n) : ℂ := F (groupPoint b u)

theorem momentOf_clear (b : Fin n) (p : Fin n → ℤ) (F : SU n → ℝ) :
    momentOf b p F = (∫ x, restrictClass b F (chart b x) * delta (chart b x) *
      conj (alternant p (chart b x)) ∂cube n) / (n.factorial:ℂ) := by
  have he (x : Vec n) : groupPoint b (chart b x) = groupPoint b x := by
    apply Subtype.ext
    change point (chart b (chart b x)) = point (chart b x)
    rw [chart_fixed b (chart_sum b x)]
  unfold momentOf
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [restrictClass,he,← character_clear (chart_sum b x),map_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem identify (b : Fin n) (ht : 0 < t) {F : SU n → ℝ}
    (hc : Continuous F) (hf : ClassFunction F)
    (hm : ∀ p : Fin n → ℤ, momentOf b p F = weight t p) :
    F = density t := by
  have hr : Continuous (restrictClass b F) :=
    Complex.continuous_ofReal.comp (hc.comp (groupPoint_cont b))
  have hp : ∀ v w : Vec n, ∑ i, v i = 0 → ∑ i, w i = 0 →
      (∀ i, zeta (v i) = zeta (w i)) → restrictClass b F v = restrictClass b F w := by
    intro v w hv hw h
    rw [restrictClass,restrictClass,groupPoint_phase b hv hw h]
  have hs : ∀ v : Vec n, ∑ i, v i = 0 → ∀ p : Equiv.Perm (Fin n),
      restrictClass b F (v ∘ p) = restrictClass b F v := by
    intro v hv p
    rw [restrictClass,restrictClass,class_perm b hf hv]
  simp_rw [momentOf_clear] at hm
  funext g
  obtain ⟨u,hu⟩ := coordinates g.property
  have he := uniqueness b ht hr hp hs hm hu.1
  rw [density_spec (by have := b.isLt; omega) ht g hu] at he
  obtain ⟨hu,U,hU⟩ := hu
  have ha : F g = F (groupPoint b u) := by
    apply hf _ _ U
    change g.val * (U : Mat n) = (U : Mat n) * point (chart b u)
    rw [chart_fixed b hu,hU]
  exact ha.trans (Complex.ofReal_injective he)

end
end HeatKernel.FirstFoot.Weyl
