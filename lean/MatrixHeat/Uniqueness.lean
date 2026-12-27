/-
Duality identifies fundamental solutions without assuming
centrality. It also gives inversion symmetry and the convolution law.
-/
import MatrixHeat.Reproduction

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K H : ℝ → SU n → ℝ} {hn : 0 < n} {s : ℝ}

theorem Fundamental.reflection (hk : Fundamental hn h K) (hh : Fundamental hn h H)
    (ht : 0 < t) (g : SU n) : H t g = K t g⁻¹ := by
  have hs := half_pos ht
  have he := hk.reproduce hh.toEquation hs hs g
  have hf := hh.reproduce hk.toEquation hs hs g⁻¹
  rw [add_halves] at he hf
  rw [← he,← hf,← integral_mul_left_eq_self (μ := haar hn)
    (fun x => H (t/2) x * K (t/2) (g⁻¹*x)) g]
  simp only [inv_mul_cancel_left,mul_comm]

theorem Fundamental.unique (hk : Fundamental hn h K) (ht : 0 < t) : K t = density t := by
  funext g
  exact (hk.reflection hk ht g).trans (hk.reflection (fundamental hn h) ht g).symm

theorem inversion (hn : 0 < n) (ht : 0 < t) (g : SU n) : density t g⁻¹ = density t g := by
  have h := fundamental hn (canonical_frame (⟨0,hn⟩ : Fin n))
  exact (h.reflection h ht g).symm

theorem product (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (g : SU n) :
    (∫ x, density s x * density t (g*x) ∂haar hn) = density (s+t) g := by
  have h := fundamental hn (canonical_frame (⟨0,hn⟩ : Fin n))
  exact h.reproduce h.toEquation hs ht g

theorem semigroup (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (g : SU n) :
    (∫ x, density s x * density t (x⁻¹*g) ∂haar hn) = density (s+t) g := by
  rw [← inversion hn (add_pos hs ht) g,← product hn hs ht]
  apply integral_congr_ae
  filter_upwards with x
  rw [← inversion hn ht (x⁻¹*g),mul_inv_rev,inv_inv]

end
end HeatKernel.FirstFoot.MatrixHeat
