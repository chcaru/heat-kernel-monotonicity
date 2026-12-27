/-
Conjugation by a unitary matrix preserves lengths of piecewise
smooth competitors. This transports the diagonal length theorem
to arbitrary traceless skew-Hermitian generators.
-/
import MatrixHeat.Lengths
import MatrixHeat.Adjoint

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Geometric
open Matrix (specialUnitaryGroup mem_specialUnitaryGroup_iff)
variable {u : Vec n} {g : ℝ → Mat n} {L : ℝ}

theorem turn_group (U : unitary (Mat n)) {M : Mat n}
    (h : M ∈ specialUnitaryGroup (Fin n) ℂ) :
    MatrixHeat.turn U M ∈ specialUnitaryGroup (Fin n) ℂ := by
  obtain ⟨hM,hd⟩ := mem_specialUnitaryGroup_iff.mp h
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩
  · exact (U * (⟨M,hM⟩ : unitary (Mat n)) * star U).property
  change ((U:Mat n) * M * star (U:Mat n)).det = 1
  rw [Matrix.det_mul,Matrix.det_mul,hd,mul_one,← Matrix.det_mul,U.property.2,Matrix.det_one]

theorem turn_length (U : unitary (Mat n)) (h : HasLength g L) :
    HasLength (fun r => MatrixHeat.turn U (g r)) L := by
  obtain ⟨hg,hc,S,ℓ,hℓ,h0,h1,hd⟩ := h
  refine ⟨fun r hr => turn_group U (hg r hr),?_,S,ℓ,hℓ,h0,h1,?_⟩
  · intro i j
    change ContinuousOn (fun r => ((U:Mat n) * g r * star (U:Mat n)) i j) _
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ =>
      (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hc l k)).mul continuousOn_const
  intro r hr hs
  obtain ⟨V,hv,he⟩ := hd r hr hs
  refine ⟨(U:Mat n) * V * star (U:Mat n),?_,?_⟩
  · intro i j
    change HasDerivAt (fun s => ((U:Mat n) * g s * star (U:Mat n)) i j) _ _
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ =>
      (HasDerivAt.fun_sum fun l _ => (hv l k).const_mul ((U:Mat n) i l)).mul_const _
  rw [speed_right (show star (U:Mat n) ∈ unitary (Mat n) from (star U).property),
    speed_left U.property]
  exact he

theorem turn_ray (U : unitary (Mat n)) (u : Vec n) (s : ℝ) :
    NormedSpace.exp (s • MatrixHeat.turn U (generator u)) =
      MatrixHeat.turn U (NormedSpace.exp (s • generator u)) := by
  rw [← map_smul,← generator_smul,exponential]
  exact Turns.exp_conj U _

theorem turn_minimizing (U : unitary (Mat n)) (hu : ∑ i, u i = 0) (hw : Width u) :
    Minimizing (MatrixHeat.turn U (generator u)) := by
  intro a b ha hab hb
  have hc : cost (MatrixHeat.turn U (generator u)) = cost (generator u) := cost_conj U _
  simp only [turn_ray,hc]
  obtain ⟨h₁,h₂⟩ := minimizing hu hw a b ha hab hb
  refine ⟨turn_length U h₁,fun f R hf h0 h1 => h₂ _ _ (turn_length (star U) hf) ?_ ?_⟩
  · rw [h0,← star_star U,star_star (star U),turn_cancel]
  rw [h1,← star_star U,star_star (star U),turn_cancel]

end
end HeatKernel.FirstFoot.CommonRay
