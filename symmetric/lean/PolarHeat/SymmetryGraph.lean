/-
A reversible isometry is uniquely determined by its center and varies continuously with the center.
-/
import PolarHeat.Symmetry

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann.Reflection
noncomputable section

variable {X : Type} [MetricSpace X] {r : ℝ} {x a b : X}

structure Reverse (x : X) (r : ℝ) (f : X → X) : Prop where
  iso : Isometry f
  law : ∀ y, dist x y < r → dist y (f y) = 2 * dist x y

variable {f g : X → X}

lemma Reverse.center (h : Reverse x r f) (hr : 0 < r) : f x = x :=
  (dist_eq_zero.mp (show dist x (f x) = 0 by
    simpa only [dist_self,mul_zero] using h.law x (by simpa using hr))).symm

lemma Reverse.distance (h : Reverse x r f) (hr : 0 < r) (y : X) :
    dist x (f y) = dist x y := by
  simpa only [h.center hr] using h.iso.dist_eq x y

theorem Reverse.unique (h : Reverse x r f) (k : Reverse x r g) (j : Joined X)
    (hr : 0 < r) (hu : ShortUnique X r) : f = g := by
  refine LocalMetric.unique j (half_pos hr) (hu.shrink (half_le_self hr.le))
    (fun a b _ => h.iso.dist_eq a b) (fun a b _ => k.iso.dist_eq a b) x ?_
  intro b hb
  exact hu.opposite b x _ _ _ (by linarith : 2 * dist x b < r)
    (dist_comm _ _) (h.distance hr b) (h.law _ (by linarith))
    (k.distance hr b) (k.law _ (by linarith))

theorem graph_closed (X : Type) [MetricSpace X] (r : ℝ) :
    IsClosed {p : X × (X → X) | Reverse p.1 r p.2} := by
  have h1 : IsClosed {p : X × (X → X) | ∀ a b, dist (p.2 a) (p.2 b) = dist a b} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
      (((continuous_apply a).comp continuous_snd).dist ((continuous_apply b).comp continuous_snd))
      continuous_const
  have h2 : IsClosed {p : X × (X → X) | ∀ y, r ≤ dist p.1 y ∨
      dist y (p.2 y) = 2 * dist p.1 y} := by
    simp only [Set.setOf_forall,Set.setOf_or]
    exact isClosed_iInter fun y => (isClosed_le continuous_const
      (continuous_fst.dist continuous_const)).union (isClosed_eq
        (continuous_const.dist ((continuous_apply y).comp continuous_snd))
          (continuous_const.mul (continuous_fst.dist continuous_const)))
  convert h1.inter h2 using 1
  ext p
  exact ⟨fun h => ⟨h.iso.dist_eq,fun y => or_iff_not_imp_left.mpr
    (fun ht => h.law y (lt_of_not_ge ht))⟩,
    fun h => ⟨Isometry.of_dist_eq h.1,fun y hy => (h.2 y).resolve_left hy.not_ge⟩⟩

theorem varies [CompactSpace X] (S : X → X → X) (hs : ∀ x, Reverse x r (S x))
    (j : Joined X) (hr : 0 < r) (hu : ShortUnique X r) : Continuous S := by
  rw [continuous_iff_isClosed]
  intro U hU
  have hc := ((graph_closed X r).inter (hU.preimage continuous_snd)).isCompact
  convert (hc.image continuous_fst).isClosed using 1
  ext x
  constructor
  · intro hx
    exact ⟨(x,S x),⟨hs x,hx⟩,rfl⟩
  rintro ⟨⟨a,f⟩,⟨hf,hg⟩,rfl⟩
  change S a ∈ U
  rw [(hs a).unique hf j hr hu]
  exact hg

end
end PolarHeat.Riemann.Reflection
