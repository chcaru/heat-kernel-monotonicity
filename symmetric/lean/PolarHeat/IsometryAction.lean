/-
Recover isometries from matrices, with smooth orbits for all infinitesimal isometries.
-/
import PolarHeat.MatrixActionSmooth
import PolarHeat.InfinitesimalIsometry

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open MatrixFlow
variable {A B : H →L[ℝ] H}

/-- Isometry associated to a matrix, extended by the identity off the group. -/
def move (T : H →L[ℝ] H) : X ≃ᵢ X := by
  classical
  exact if hT : T ∈ h.group then hT.choose else IsometryEquiv.refl X

theorem rep_move (ha : A ∈ h.group) : h.rep (h.move A) = A := by
  rw [move,dif_pos ha]
  exact ha.choose_spec

theorem move_rep (e : X ≃ᵢ X) : h.move (h.rep e) = e :=
  h.inj_rep (h.rep_move ⟨e,rfl⟩)

theorem move_apply (ha : A ∈ h.group) (x : X) : b (h.move A x) = A (b x) := by
  rw [← h.apply,h.rep_move ha]

theorem move_mul (ha : A ∈ h.group) (hb : B ∈ h.group) (x : X) :
    h.move (A * B) x = h.move A (h.move B x) := by
  apply h.inj
  rw [h.move_apply (h.mul_mem ha hb),h.move_apply ha,h.move_apply hb]
  rfl

theorem move_one (x : X) : h.move 1 x = x := by
  rw [← h.one,h.move_rep]
  rfl

variable [CompactSpace X]

theorem move_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y] {T : Y → H →L[ℝ] H}
    (ht : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,H →L[ℝ] H) ∞ T)
    (hm : ∀ y, T y ∈ h.group) {f : Y → X} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (fun y => h.move (T y) (f y)) := by
  apply h.recover
  simp only [Function.comp_def,h.move_apply (hm _)]
  exact ht.clm_apply (h.smooth.comp hf)

variable [FiniteDimensional ℝ H]

theorem orbit_smooth (ha : A ∈ h.algebra) (x : X) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => h.move (flow A t) x) := by
  apply h.move_smooth _ (h.member ha) contMDiff_const
  exact contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp (contDiff_id.smul contDiff_const))

theorem orbit_add (ha : A ∈ h.algebra) (s t : ℝ) (x : X) :
    h.move (flow A (s+t)) x = h.move (flow A s) (h.move (flow A t) x) := by
  rw [product,h.move_mul (h.member ha s) (h.member ha t)]

end
end PolarHeat.Representation.Full
