/-
From the differential equation on the torus to the scalar Fourier
evolution. No spectral expansion is assumed.
-/
import FirstFoot.TorusLaplacian

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

structure Equation (G : ℝ → Vec n → ℂ) : Prop where
  space : ∀ s : ℝ, 0 < s → ContDiff ℝ 2 (G s)
  time : ContinuousOn (fun p : ℝ × Vec n => radial (G p.1) p.2)
    (Set.Ioi 0 ×ˢ Set.univ)
  heat : ∀ s : ℝ, 0 < s → ∀ x : Vec n,
    HasDerivAt (fun r => G r x) (radial (G s) x) s

theorem evolve {G : ℝ → Vec n → ℂ} (h : Equation G) (ht : 0 < t)
    (hp : Periodic (G t)) (q : Fin n → ℤ) :
    HasDerivAt (fun s => coefficient q (G s))
      (-(casimir q:ℂ) * coefficient q (G t)) t := by
  rw [← coefficient_radial (h.space t ht) hp]
  refine coefficient_deriv (f := G) (g := fun s => radial (G s)) q (half_lt_self ht)
    (lt_add_one t) ?_ ?_ ?_
  · exact fun r hr => (h.space r ((half_pos ht).trans_le hr.1)).continuous
  · exact h.time.mono fun p hp' => ⟨(half_pos ht).trans_le hp'.1.1,hp'.2⟩
  · exact fun r hr => h.heat r ((half_pos ht).trans_le hr.1)

end
end HeatKernel.FirstFoot.Torus
