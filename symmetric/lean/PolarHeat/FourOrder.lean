/-
Strict metric order in the enlarged F₄ chamber with either length allowed to be absent.
-/
import PolarHeat.FourInvariant
import PolarHeat.FourShort
import PolarHeat.FourLong

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


lemma ListData.mixed (h : ListData R A B C D)
    (hx : Inside ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫)
    {f : Fin 4 → V} (hf : Columns A B C D f) (i j : Fin 4) (he : i ≠ j) :
    0 ≤ mass R (mixedTest x (f i) (f j)) := by
  obtain ⟨s,l,hs,hl,hg⟩ := h
  obtain ⟨c1,c2,c3,c4⟩ := hf
  obtain ⟨e12,e13,e14⟩ := hx.upper
  obtain ⟨e23,e24,e34⟩ := hx.lower
  have h12 : 0 ≤ mass R (mixedTest x (f 0) (f 1)) := by
    rw [hg _ (mixed_even _ _ _),expand_s12 x c1 c2,expand_l12 x c1 c2]
    exact add_nonneg (mul_nonneg hs e12.1) (mul_nonneg hl e12.2)
  have h13 : 0 ≤ mass R (mixedTest x (f 0) (f 2)) := by
    rw [hg _ (mixed_even _ _ _),expand_s13 x c1 c3,expand_l13 x c1 c3]
    exact add_nonneg (mul_nonneg hs e13.1) (mul_nonneg hl e13.2)
  have h14 : 0 ≤ mass R (mixedTest x (f 0) (f 3)) := by
    rw [hg _ (mixed_even _ _ _),expand_s14 x c1 c4,expand_l14 x c1 c4]
    exact add_nonneg (mul_nonneg hs e14.1) (mul_nonneg hl e14.2)
  have h23 : 0 ≤ mass R (mixedTest x (f 1) (f 2)) := by
    rw [hg _ (mixed_even _ _ _),expand_s23 x c2 c3,expand_l23 x c2 c3]
    exact add_nonneg (mul_nonneg hs e23.1) (mul_nonneg hl e23.2)
  have h24 : 0 ≤ mass R (mixedTest x (f 1) (f 3)) := by
    rw [hg _ (mixed_even _ _ _),expand_s24 x c2 c4,expand_l24 x c2 c4]
    exact add_nonneg (mul_nonneg hs e24.1) (mul_nonneg hl e24.2)
  have h34 : 0 ≤ mass R (mixedTest x (f 2) (f 3)) := by
    rw [hg _ (mixed_even _ _ _),expand_s34 x c3 c4,expand_l34 x c3 c4]
    exact add_nonneg (mul_nonneg hs e34.1) (mul_nonneg hl e34.2)
  fin_cases i <;> fin_cases j <;> first | exact (he rfl).elim | assumption |
    rw [mixed_comm]; assumption

theorem Quad.tests [FiniteDimensional ℝ V] (h : Quad r u v w z) (hs : space (axes u v w z) = ⊤)
    (hr : ListData R (rescale r u) (rescale r v) (rescale r w) (rescale r z)) :
    PanelTests (axes u v w z) (lattice u v w z) R := by
  obtain ⟨E,hE⟩ := h.chamber
  have ha := E.allowed
  have hl := chamber_alone E
  rw [hE] at ha hl
  exact ⟨h.frame,hs,hl,ha,fun _ hw => hr.invariant ((h.action hw).scale r),
    fun _ hx => hr.free (h.inside hx),fun _ hx => hr.mixed (h.inside hx) h.columns⟩

open MeasureTheory

theorem order [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} {M : LocalFlats X (lattice u v w z)}
    {K : ℝ → X → X → ℝ} {G : ℝ → V → ℝ} {t : ℝ}
    (p : SpectralSpace M μ K G) (h : PolarData (lattice u v w z) R G)
    (hu : Quad r u v w z) (hs : space (axes u v w z) = ⊤)
    (hr : ListData R (rescale r u) (rescale r v) (rescale r w) (rescale r z)) (ht : 0 < t) :
    StrictlyDecreases (K t) := h.order p (hu.tests hs hr) ht
end
end PolarHeat.PDE.Four
