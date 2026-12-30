/-
Obtain the simplex comparison from geometric inclusion, wall symmetry and signs of log J.
-/
import PolarHeat.CoordinateOrder

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

open MeasureTheory
variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} {M : LocalFlats X L} {G : ℝ → V → ℝ}
    (p : SpectralSpace M μ K G)

variable (c : Coordinates k V)

/-- Conditions on a folded simplex. Only inclusion in the nearest cell is needed. -/
structure Conditions (c : Coordinates k V) (L : Submodule ℤ V) (J : V → ℝ)
    (G : ℝ → V → ℝ) : Prop where
  cell : ∀ x, c.simplex x → InCell L x
  symmetry : ∀ t, 0 < t → ∀ w ∈ panels c.axes, ∀ x, G t (w.flip x) = G t x
  positive : ∀ x, c.inside x → 0 < J x
  cooperative : ∀ x, c.inside x → ∀ i j, i ≠ j →
    0 ≤ second (log ∘ J) x (c.axis i) (c.axis j)

variable {c}

theorem Conditions.regular (h : Conditions c L (jac R n) G)
    (a : CentralForm R L) (hn : Natural R n)
    (hx : InteriorPoint (panels c.axes) x) : Free R x :=
  by_contra fun hs => (h.positive _ ((c.inside_iff _).mpr hx)).ne' (jac_zero a hn hs)

theorem Conditions.mixed (h : Conditions c L (jac R n) G)
    (a : CentralForm R L) (hn : Natural R n)
    (hx : InteriorPoint (panels c.axes) x) : Mixed c.axes R x := by
  intro i j hij
  rw [← matrix_symm,← neg_nonneg,← log_matrix hn (h.regular a hn hx)]
  rw [Coordinates.axes,Coordinates.axes,second,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_nonneg (c.side_pos j).le (mul_nonneg (c.side_pos i).le
    (h.cooperative _ ((c.inside_iff _).mpr hx) i j hij))

lemma Conditions.alone {J : V → ℝ} (h : Conditions c L J G)
    (x : V) (hx : x ∈ region (panels c.axes)) (hz : x ∈ L) : x = 0 := by
  have he := (h.cell _ ((c.simplex_iff _).mpr hx)).2 x hz
  simpa using he

include p in
theorem Conditions.order [FiniteDimensional ℝ V] (h : Conditions c L (jac R n) G)
    (a : CentralForm R L) (hn : Natural R n) (d : PolarData L R G) :
    Compared c.axes G ∧ ∀ t, 0 < t → StrictlyDecreases (K t) := by
  have he : Equation (panels c.axes) R G :=
    ⟨fun i x hx => h.regular a hn hx i,d.normal,h.symmetry,
      fun t ht x hx => d.equation t ht x (h.regular a hn hx)⟩
  exact coordinate_order p d c.frame c.span h.alone he fun _ hx => h.mixed a hn hx

end Ordered

end
end PolarHeat.Harmonic
