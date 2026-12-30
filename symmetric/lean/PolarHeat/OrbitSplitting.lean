/-
A nontrivial orthogonal partition with independent periods splits the Riemannian metric.
-/
import PolarHeat.BinaryOrbit
import PolarHeat.SummandDistance
import PolarHeat.SymmetricManifold

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

omit [FiniteDimensional ℝ T] in
theorem piece_nontrivial {D : Submodule ℝ T} (hD : D ≠ (⊥ : Submodule ℝ T)) : Nontrivial (q.piece D) := by
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  obtain ⟨r,hr,-,hs⟩ := q.short
  let t := r/2 / ‖v‖
  have ht : 0 < t := by unfold t; positivity
  have he : ‖t • v‖ = r/2 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  have hd := hs (t • v) (by rw [he]; linarith)
  refine ⟨q.base D,q.coord (D.smul_mem t hv),fun e => ?_⟩
  have hx : q.o = q.exp (t • v) := congrArg Subtype.val e
  rw [hx,dist_self,he] at hd
  linarith

include q in
theorem splits (p : M.Partition h S) (d : IndependentPeriods (M.periods h) S)
    (hl : S ≠ ⊥) (hr : S ≠ ⊤) : Riemann.Splits X := by
  have hs {B : Submodule ℝ F} (hn : B ≠ ⊥) : M.side B ≠ ⊥ := by
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    intro e
    have hm := (M.side_axis h).mpr hv
    rw [e,Submodule.mem_bot] at hm
    exact hn (Subtype.ext hm)
  have h₁ := q.piece_nontrivial (hs hl)
  have h₂ := q.piece_nontrivial (D := (M.side S)ᗮ) (by
    rw [M.side_orthogonal h p]
    exact hs (mt Submodule.orthogonal_eq_bot_iff.mp hr))
  have h₃ : Radial q (M.side S) := fun _ hv _ hw => q.radial_split h p d hv hw
  exact ⟨_,_,inferInstance,inferInstance,h₁,h₂,q.binary (M.side_summand h p) h₃,
    q.binary_dist (M.side_summand h p) h₃⟩

end Orbit
end SymmetricPair
end
end PolarHeat
