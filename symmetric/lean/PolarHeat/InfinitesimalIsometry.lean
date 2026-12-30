/-
Infinitesimal isometries are skew and closed under conjugation and the Lie bracket.
-/
import PolarHeat.IsometryGenerators

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open MatrixFlow
variable [FiniteDimensional ℝ H] [CompactSpace X]
    {A B : H →L[ℝ] H}

theorem conjugate {U V : H →L[ℝ] H} (hu : U ∈ h.group) (hv : V ∈ h.group)
    (hi : U*V = 1) (ha : A ∈ h.algebra) : U * A * V ∈ h.algebra := by
  apply h.arc _ (((init A).const_mul U).mul_const V)
  · exact fun t => h.mul_mem (h.mul_mem hu (h.member ha t)) hv
  · simp [hi]

theorem tangent_mem {V : Submodule ℝ (H →L[ℝ] H)} {c : ℝ → H →L[ℝ] H}
    (hd : HasDerivAt c A 0) (hc : ∀ t, c t ∈ V) : A ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  exact Eventually.of_forall fun t => V.smul_mem _ (V.sub_mem (hc _) (hc _))

theorem bracket (ha : A ∈ h.algebra) (hb : B ∈ h.algebra) : A*B - B*A ∈ h.algebra := by
  have hd : HasDerivAt (fun t => flow A t * B * flow A (-t)) (A*B-B*A) 0 := by
    simpa [Pi.mul_def,sub_eq_add_neg] using ((init A).mul_const B).mul (neg_init A)
  exact tangent_mem hd (fun t =>
    h.conjugate (h.member ha t) (h.member ha (-t)) (reverse A t) hb)

theorem skew (ha : A ∈ h.algebra) (u v : H) : ⟪u,A v⟫ + ⟪A u,v⟫ = 0 := by
  have hc (x : H) : HasDerivAt (fun t => flow A t x) (A x) 0 := by
    simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) x)
  have ht := (hc u).inner ℝ (hc v)
  have hi : (fun t => ⟪flow A t u,flow A t v⟫) = fun _ => ⟪u,v⟫ := by
    ext t
    obtain ⟨e,he⟩ := h.member ha t
    rw [← he,h.inner]
  rw [hi] at ht
  simpa using ht.unique (hasDerivAt_const 0 ⟪u,v⟫)

end
end PolarHeat.Representation.Full
