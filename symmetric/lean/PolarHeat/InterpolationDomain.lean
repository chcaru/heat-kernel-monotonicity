/-
Compact parametrization of all short pairs by two tangent vectors.
-/
import PolarHeat.ShortRayIdentity
import PolarHeat.FactorLogarithms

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
namespace Normal
variable {q} (d : q.Normal)

theorem half_short (a : Ball (T := T) (d.r/2)) : ‖a.val‖ < d.r :=
  lt_of_le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right] using a.2 : ‖a.val‖ ≤ d.r/2)
    (half_lt_self d.pos)

variable {r : ℝ}

def ends (a : Ball (T := T) r) (b : Ball (T := T) (d.r/2)) :
    NearPair X (d.r/2) :=
  ⟨(q.exp a,q.move (M.travel a) (q.exp b)),by
    rw [← q.shift_pole a.val,(q.move _).dist_eq,(d.near _ (d.half_short b)).1]
    simpa only [Metric.mem_closedBall,dist_zero_right] using b.2⟩

theorem ends_onto (hr : ∀ x, dist q.o x ≤ r) :
    Surjective (fun u : Ball (T := T) r × Ball (T := T) (d.r/2) => d.ends u.1 u.2) := by
  rintro ⟨⟨x,y⟩,h⟩
  obtain ⟨a,rfl,he⟩ := q.shortest x
  obtain ⟨z,rfl⟩ := (q.move (M.travel a)).surjective y
  obtain ⟨b,rfl,hb⟩ := q.shortest z
  refine ⟨(⟨a,by rw [Metric.mem_closedBall,dist_zero_right,he]; apply hr⟩,⟨b,?_⟩),rfl⟩
  change dist (q.exp a) (q.move (M.travel a) (q.exp b)) ≤ _ at h
  rw [← q.shift_pole a,(q.move _).dist_eq] at h
  rwa [Metric.mem_closedBall,dist_zero_right,hb]

variable [CompactSpace X]

theorem continuous_shift : Continuous (fun p : T × T => q.move (M.travel p.1) (q.exp p.2)) := by
  apply (q.continuous.isClosedEmbedding q.inj).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,q.action (M.travel_mem _),q.image]
  have ht : Continuous M.travel := (MatrixFlow.smooth.comp M.P.contDiff).continuous
  exact (ht.comp continuous_fst).clm_apply (M.smooth_point.continuous.comp continuous_snd)

theorem continuous_ends : Continuous
    (fun u : Ball (T := T) r × Ball (T := T) (d.r/2) => d.ends u.1 u.2) :=
  ((q.exp_cont.comp continuous_fst.subtype_val).prodMk
    ((continuous_shift (q := q)).comp (continuous_fst.subtype_val.prodMk
      continuous_snd.subtype_val))).subtype_mk _

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
