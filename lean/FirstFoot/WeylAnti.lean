/-
For an alternating function on the torus, the ordinary Fourier
tests on the symmetrized cube are exactly alternant tests on one
cube.
-/
import FirstFoot.WeylOrthogonal

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def Alternating (F : Vec n → ℂ) : Prop :=
  ∀ x : Vec n, ∑ i, x i = 0 → ∀ p : Equiv.Perm (Fin n),
    F (x ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * F x

theorem delta_perm (u : Vec n) (p : Equiv.Perm (Fin n)) :
    delta (u ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * delta u :=
  Matrix.det_permute' p (Matrix.of fun i j => oscillation (staircase n i) (u j))

theorem wave_reindex (m : Fin n → ℤ) (u : Vec n) (p : Equiv.Perm (Fin n)) :
    wave m (u ∘ p.symm) = wave (m ∘ p) u := by
  rw [wave,wave,← Equiv.prod_comp p (fun j => oscillation (m j) ((u ∘ p.symm) j))]
  simp

theorem anti_projection {F : Vec n → ℂ} (hf : Alternating F) (hu : ∑ i, u i = 0)
    (m : Fin n → ℤ) :
    (∑ p : Equiv.Perm (Fin n), F (u ∘ p.symm) * wave m (u ∘ p.symm)) =
      F u * conj (alternant (-m) u) := by
  rw [alternant_sum,map_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have he : (-m) ∘ p = -(m ∘ p) := rfl
  rw [hf u hu,Equiv.Perm.sign_symm,wave_reindex,map_mul,map_intCast,he,wave_neg,
    starRingEnd_self_apply]
  ring

theorem anti_orthogonal (b : Fin n) {F : Vec n → ℂ} (hc : Continuous F)
    (hf : Alternating F) (hz : ∀ m : Fin n → ℤ,
      (∫ x, F (chart b x) * conj (alternant m (chart b x)) ∂cube n) = 0) :
    Orthogonal b F := by
  refine ⟨hc,fun m => ?_⟩
  have h : Continuous (fun x => F x * wave m x) := hc.mul (wave_cont m)
  rw [sym_integral b h]
  have hi (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :
      Integrable (fun x => F (frame b p x) * wave m (frame b p x)) (cube n) :=
    cube_int (h.comp (frame_cont b p))
  rw [← integral_finsetSum _ hi]
  simp only [frame,anti_projection hf (chart_sum b _),hz]

end
end HeatKernel.FirstFoot.Weyl
