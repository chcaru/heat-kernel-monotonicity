/-
Continuity descends to the group from the torus by compactness.
Choosing a continuous diagonalization is unnecessary.
-/
import FirstFoot.WeylClass
import Mathlib.Topology.Algebra.Star.Unitary

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns
open scoped Matrix.Norms.L2Operator

theorem unitary_compact (hn : 0 < n) : CompactSpace ↥(unitary (Mat n)) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : CStarAlgebra (Mat n) := {}
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Mat n) 1).of_isClosed_subset isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary hU]

theorem rep_coordinates (b : Fin n) (g : SU n) :
    ∃ u ∈ region b, Coordinates g.val u := by
  obtain ⟨v,hv,U,hU⟩ := coordinates g.property
  obtain ⟨u,hu,he⟩ := region_rep b hv
  refine ⟨u,hu,region_sum hu,U,?_⟩
  have hp : point u = point v := by
    unfold point
    congr 1
    funext i
    simpa only [Function.comp_apply,zeta_phase] using he i
  rw [hp,hU]

theorem point_cont : Continuous (point (n := n)) := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,Turns.phase]
  fun_prop

theorem descend (b : Fin n) {F : SU n → ℝ} {H : Vec n → ℝ} (hc : Continuous H)
    (he : ∀ g : SU n, ∀ u : Vec n, Coordinates g.val u → F g = H u) :
    Continuous F := by
  letI : CompactSpace ↥(unitary (Mat n)) := unitary_compact (by have := b.isLt; omega)
  letI : CompactSpace ↥(region b) := isCompact_iff_compactSpace.mp (region_compact b)
  let X := SU n × ↥(region b) × ↥(unitary (Mat n))
  let g : X → Mat n := fun p => p.1.val
  let v : X → Vec n := fun p => p.2.1.val
  let w : X → Mat n := fun p => p.2.2.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_fst
  have hv : Continuous v := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous w := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  rw [continuous_iff_isClosed]
  intro s hs
  let A : Set X := {p | g p * w p = w p * point (v p)} ∩ (H ∘ v) ⁻¹' s
  have ha : IsClosed A := (isClosed_eq (hg.mul hw) (hw.mul (point_cont.comp hv))).inter
    (hs.preimage (hc.comp hv))
  have hp : F ⁻¹' s = Prod.fst '' A := by
    ext M
    constructor
    · intro hM
      obtain ⟨u,hu,hc⟩ := rep_coordinates b M
      obtain ⟨U,hU⟩ := hc.2
      refine ⟨(M,⟨u,hu⟩,U),⟨hU,?_⟩,rfl⟩
      change H u ∈ s
      rw [← he M u hc]
      exact hM
    rintro ⟨⟨G,y,U⟩,⟨hG,hy⟩,rfl⟩
    change F G ∈ s
    rw [he G y.val ⟨region_sum y.property,U,hG⟩]
    exact hy
  rw [hp]
  exact isClosedMap_fst_of_compactSpace _ ha

end
end HeatKernel.FirstFoot.Weyl
