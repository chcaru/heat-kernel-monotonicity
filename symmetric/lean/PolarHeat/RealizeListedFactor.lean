/-
Equip a factor from the metric list, up to isometry, with its standard smooth symmetric realization.
-/
import PolarHeat.SmoothList
import PolarHeat.RoundOrder
import PolarHeat.TorusClaim

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {Y : Type} [MetricSpace Y]

open Round Round.Frames Module

theorem realize [Nonempty Y] (h : FlatBlocks.Single Y ∨ Joint Y ∨ TableFactor Y) :
    ∃ (Z : Type) (_ : MetricSpace Z) (F : Type) (_ : NormedAddCommGroup F)
      (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : ChartedSpace F Z) (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,F) z))
      (_ : Y ≃ᵢ Z), Symmetric F Z ∧ SmoothPiece F Z := by
  rcases h with ⟨D,i,j,k,L,d,m,hl,⟨e⟩⟩|b|⟨hi,D,i,j,k,a,c,s,l⟩
  · obtain ⟨a,c,s⟩ := (torus_all L).1
    exact ⟨Flat L,inferInstance,D,i,j,k,a,c,e,s,.inl ⟨D,i,j,k,L,d,m,hl,⟨IsometryEquiv.refl _⟩⟩⟩
  · have hb := b
    obtain ⟨D,d₁,d₂,d₃,hd,z,hz,q,hq,hc⟩ := b
    let h : Projection z z q := ⟨hz,hz,hq,hc⟩
    let G := EuclideanSpace ℝ (Fin (finrank ℝ D - 1))
    have hg : 2 ≤ finrank ℝ G := by simp [G]; omega
    haveI : Nontrivial G := finrank_pos_iff.mp (by omega : 0 < finrank ℝ G)
    obtain ⟨v,hv⟩ := exists_ne (0:G)
    let u : UnitVec G := ⟨‖v‖⁻¹ • v,by rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    haveI : Nonempty (UnitVec G) := ⟨u⟩
    obtain ⟨s⟩ := planes D
    obtain ⟨a,-⟩ := hq (Classical.arbitrary Y)
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    exact ⟨Y,inferInstance,Two G,inferInstance,inferInstance,inferInstance,_,_,IsometryEquiv.refl _,s.realized h,.inr (.inl hb)⟩
  · exact ⟨Y,inferInstance,D,i,j,k,a,c,IsometryEquiv.refl _,s,.inr (.inr ⟨hi,l⟩)⟩

end ProductMetric

end
end PolarHeat.Riemann
