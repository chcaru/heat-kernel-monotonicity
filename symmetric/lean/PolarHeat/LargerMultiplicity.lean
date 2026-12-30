/-
Transfer the larger-multiplicity test to any matched signed B3 frame.
-/
import PolarHeat.SignedRadius
import PolarHeat.AxisLarger
import PolarHeat.MatchedFrequencies

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open PDE Real
variable [FiniteDimensional ℝ T] (h : M.Flat F)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {A : W ≃ₗᵢ[ℝ] F}
    (d : Simple Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

variable {ρ m s : ℝ} {f : Fin (2+1) → W}

include d g in
theorem matched_active {x : W} (hx : 0 < Dynkin.mult Q x) :
    (finrank ℝ (M.rootSpace (π • A x)) : ℝ) = Dynkin.mult Q x := by
  obtain ⟨i,hi,hx⟩ := d.weight _ hx
  rw [Dynkin.mult,hx]
  rcases hi with rfl|rfl
  · exact M.index_rank h g _
  rw [map_neg,smul_neg,M.root_neg,M.index_rank h g]

open ClassicalType
include d g in
theorem B_gap (a : Family ρ s 0 m f Q) (v : F) (hv : 2*(π^2*ρ⁻¹) < ‖v‖^2) :
    M.Missing v := by
  have hp := mul_pos (sq_pos_of_pos pi_pos) (inv_pos.mpr a.positive)
  have ne : v ≠ 0 := by
    intro e
    rw [e,norm_zero] at hv
    linarith
  refine ⟨ne,?_⟩
  by_contra hn
  obtain ⟨j,hj⟩ := M.freq_size h ne hn
  obtain ⟨i,rfl⟩ := g.index.surjective j
  rw [hj,M.matched_radius h g] at hv
  linarith [mul_le_mul_of_nonneg_left (a.radius d i) (sq_nonneg π)]

include d g in
theorem B_larger (a : Family ρ s 0 m f Q) (hl : m < s) : m = 1 := by
  let p := rescale ρ ∘ f
  let P := fun i => π • A (p i)
  have hp := mul_pos (sq_pos_of_pos pi_pos) a.frame.pos
  have hs (i) : ‖P i‖^2 = π^2*ρ⁻¹ := by unfold P;rw [scaled_norm,a.frame.norm_sq]
  have ho (i j) (hij : i ≠ j) : ⟪P i,P j⟫ = 0 := by
    unfold P
    rw [real_inner_smul_left,real_inner_smul_right,A.inner_map_map,a.frame.ortho hij,mul_zero,mul_zero]
  have hu (i) : (finrank ℝ (M.rootSpace (P i)) : ℝ) = s := by
    have he := axis_value a.rows a.frame i
    exact (M.matched_active h d g ((a.middle.trans hl).trans_eq he.symm)).trans he
  have he (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i+P j)) : ℝ) = m := by
    have hv := middle_value a.rows a.frame hij
    have hh := (M.matched_active h d g (a.middle.trans_eq hv.symm)).trans hv
    rw [map_add,smul_add] at hh
    exact hh
  exact M.axis_larger hp (M.B_gap h d g a) (hs 0) (hs 1) (hs 2)
    (ho 0 1 (by decide)) (ho 0 2 (by decide)) (ho 1 2 (by decide)) h a.middle hl
    (he 0 2 (by decide)) (hu 2) (he 0 1 (by decide)) (hu 0)

end SymmetricPair
end
end PolarHeat
