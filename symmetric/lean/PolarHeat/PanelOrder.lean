/-
The ordered simplex criterion, with arbitrary edge lengths and removable walls.
-/
import PolarHeat.PoleControl
import PolarHeat.Cooperative

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {n : ℕ} {f : Fin (n+1) → V} {G : ℝ → V → ℝ} {t r : ℝ}


lemma panels_compact (hf : Frame f) (hs : space f = ⊤) : IsCompact (region (panels f)) := by
  let a := ‖f 0‖ ^ 2 / 2
  refine (isCompact_closedBall (0 : V) (√(∑ i, a / ‖f i‖ ^ 2 * a))).of_isClosed_subset
    (region_closed _) ?_
  intro x hx
  have hb := panels_bounds (show ‖f 0‖ ^ 2 = 2 * a by unfold a; ring) x hx
  rw [Metric.mem_closedBall, dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),
    sq_sqrt (by unfold a; positivity), ← real_inner_self_eq_norm_sq,
    hf.form (show x ∈ space f by rw [hs]; trivial)]
  exact sum_le_sum fun i _ => mul_le_mul (div_le_div_of_nonneg_right (hb i).2 (hf.pos i).le)
    (hb i).2 (hb i).1 (div_nonneg (by unfold a; positivity) (hf.pos i).le)

lemma panels_admissible (hf : Frame f) (hs : space f = ⊤)
    (h : ∀ x, InteriorPoint (panels f) x → Mixed f R x) :
    Admissible (panels f) (orthant f) R where
  finite := ((Set.finite_range _).insert _).insert _
  compact := panels_compact hf hs
  interior := hf.panels_interior (half_pos (hf.pos 0)) (by ring)
  cone := orthant_cone _
  project w hw _ hx := hf.projection (panels_normal w hw) hx
  compatible x hx := (h x hx).compatible hf hs

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}

structure SourceBounds (G : ℝ → V → ℝ) (F : Set (Mirror V)) : Prop where
  pos : ∀ t, 0 < t → ∀ x, 0 < G t x
  estimates : ∃ r, 0 < r ∧ NearSource G r ∧ AwaySource G r (region F)

theorem panels_order (p : SpectralSpace M μ K G) (hf : Frame f) (hs : space f = ⊤)
    (h : Equation (panels f) R G)
    (hw : ∀ w ∈ panels f, w.Allowed L)
    (hm : ∀ x, InteriorPoint (panels f) x → Mixed f R x)
    (hb : SourceBounds G (panels f)) (ht : 0 < t) : StrictlyDecreases (K t) := by
  obtain ⟨r,-,hn,ha⟩ := hb.estimates
  have hd (t : ℝ) (ht : 0 < t) := (p.regular.1.smooth t ht).differentiable one_ne_zero
  refine h.order p (panels_admissible hf hs hm) ?_
    (fun x hx => ⟨by rw [hs]; trivial, panels_positive hx⟩) hw
    (hn.initial hf hs hd h.mirror hb.pos ha) ht
  simp [region,panels,Mirror.Holds,Mirror.cut]

  linarith [sq_nonneg ‖f 0‖]
end
end PolarHeat.PDE
