/-
Transfer heat values, finiteness and the fixed rising geodesic, with no condition at negative times.
-/
import PolarHeat.GrassmannFrameIsometry
import PolarHeat.MetricInvariance
import PolarHeat.AssertionIsometry

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

open Riemann

variable [CompactSpace U] [CompactSpace W] {P : Ordered s → U} {Q : Ordered s → W}
    {K : ℝ → U → U → ℝ} {H : ℝ → W → W → ℝ}

theorem Framed.transfer (a : Framed r P) (b : Framed r Q) (k : Canonical K) (h : Canonical H) :
    (∀ t, 0 < t → ∀ A B, H t (Q A) (Q B) = K t (P A) (P B)) ∧
    ({t | Good K t}.Finite → {t | Good H t}.Finite) ∧ (FixedRise K → FixedRise H) := by
  obtain ⟨I,e⟩ := a.equivalent b
  have z (t) (ht : 0 < t) : H t = carry I K t := h.unique (k.pull I.symm) ht
  refine ⟨?_,?_,?_⟩
  · intro t ht A B
    rw [z t ht,carry,← e,← e,I.symm_apply_apply,I.symm_apply_apply]
  · intro f
    apply f.subset
    intro t ht
    change Good H t at ht
    have hz := z t ht.1
    apply (good_carry I).mp
    unfold Good at ht ⊢
    rwa [← hz]
  intro hr
  obtain ⟨γ,g,t,n,T,hT,h⟩ := hr.carry I
  refine ⟨γ,g,t,n,T,hT,?_⟩
  intro u hu
  rw [z u (hT.trans_le hu)]
  exact h u hu

end
end PolarHeat.ThreePlane
