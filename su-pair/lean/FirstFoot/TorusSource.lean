/-
Point-source data against continuous phase tests imply the initial
condition for each character. The polynomial realization agrees with
the derivative-column ratio at every multiplicity.
-/
import FirstFoot.TorusTranslate

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns (SU)

theorem polynomial_character (hn : 0 < n) (hu : ∑ i, u i = 0) (p : Fin n → ℤ) :
    Weyl.polynomial hn p u = character u p := by
  rw [character_ratio hu]
  apply (eq_div_iff (denominator_ne hu)).mpr
  refine tendsto_nhds_unique_of_eventuallyEq
    (((polynomial_cont hn p).continuousAt.tendsto.comp (slide_limit u)).mul
      (shifted_limit u (staircase n))) (shifted_limit u p) ?_
  filter_upwards [self_mem_nhdsWithin] with e h
  have he : e ≠ 0 := h
  apply mul_left_cancel₀ (pow_ne_zero (totalOrder u) (Complex.ofReal_ne_zero.mpr he))
  have ha := polynomial_clear hn (slide_sum hn hu e) p
  rw [Weyl.delta,slide_det,slide_det,mul_left_comm] at ha
  exact ha

theorem polynomial_phase (hn : 0 < n) (p : Fin n → ℤ) {v : Vec n}
    (he : ∀ i, zeta (u i) = zeta (v i)) :
    Weyl.polynomial hn p u = Weyl.polynomial hn p v := by
  have hz : zeta ∘ u = zeta ∘ v := funext he
  simp only [Weyl.polynomial,Weyl.table,stepMatrix,hz]

def PointSource (b : Fin n) (K : ℝ → SU n → ℝ) : Prop :=
  ∀ F : Vec n → ℂ, Continuous F →
    (∀ u v : Vec n, (∀ i, zeta (u i) = zeta (v i)) → F u = F v) →
    Tendsto (fun t =>
      (∫ x, (K t (groupPoint b x):ℂ) * conj (F (chart b x)) *
        (‖Weyl.delta (chart b x)‖^2:ℝ) ∂cube n) / (n.factorial:ℂ))
      (𝓝[>] 0) (𝓝 (conj (F 0)))

theorem initial_moments {b : Fin n} {K : ℝ → SU n → ℝ} (h : PointSource b K)
    (p : Fin n → ℤ) :
    Tendsto (fun s => momentOf b p (K s)) (𝓝[>] 0) (𝓝 (character 0 p)) := by
  have hn : 0 < n := by have := b.isLt; omega
  have he := h (Weyl.polynomial hn p) (polynomial_cont hn p) (fun _ _ => polynomial_phase hn p)
  simp only [polynomial_character hn (chart_sum b _),polynomial_character hn
    (by simp : ∑ i, (0:Vec n) i = 0)] at he
  have hz : conj (character 0 p) = character 0 p := by
    rw [character_origin,dimension,vandermonde_product]
    simp
  rw [hz] at he
  exact he

end
end HeatKernel.FirstFoot.Torus
