/-
A short logarithm for the product of two transvections, with its intrinsic length.
-/
import PolarHeat.SymmetricOrbit
import PolarHeat.OrbitLogarithm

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

structure Normal where
  r : ℝ
  pos : 0 < r
  le : r ≤ q.sym.r
  L : H → T
  near : ∀ v, ‖v‖ < r → dist q.o (q.exp v) = ‖v‖ ∧
    L (M.point v) = v ∧ ContDiffAt ℝ ∞ L (M.point v)

theorem normal [FiniteDimensional ℝ T] : Nonempty q.Normal := by
  obtain ⟨r,hr,hr',hh⟩ := q.short
  obtain ⟨L,s,hs,hL⟩ := M.log_exists
  exact ⟨min r s,lt_min hr hs,le_trans (min_le_left _ _) hr',L,
    fun v hv => ⟨hh v (lt_min_iff.mp hv).1,hL v (lt_min_iff.mp hv).2⟩⟩

theorem shift_pole (v : T) : q.move (M.travel v) q.o = q.exp v := by
  apply q.inj
  rw [q.action (M.travel_mem v),q.center,q.image];rfl

theorem sep (a b : T) :
    dist (q.exp (-a)) (q.exp b) = dist q.o (q.move (M.travel a) (q.exp b)) := by
  rw [← (q.move (M.travel a)).dist_eq (q.exp (-a)) _, ← q.shift_pole,
    M.travel_neg,← q.mul (M.travel_mem a) (M.inv (M.travel_mem a)),
    (M.unitary (M.travel_mem a)).1,q.move_one]

namespace Normal

variable {q} (d : q.Normal) {a b : T}

theorem inj (ha : ‖a‖ < d.r) (hb : ‖b‖ < d.r) (e : M.point a = M.point b) : a = b := by
  rw [← (d.near a ha).2.1,e,(d.near b hb).2.1]

def mix (a b : T) := d.L (M.travel a (M.point b))

theorem mixed (h : ‖a‖ + ‖b‖ < d.r) :
    M.point (d.mix a b) = M.travel a (M.point b) ∧
    ‖d.mix a b‖ = dist (q.exp (-a)) (q.exp b) ∧
    ‖d.mix a b‖ ≤ ‖a‖ + ‖b‖ ∧ ContDiffAt ℝ ∞ d.L (M.travel a (M.point b)) := by
  obtain ⟨c,hc,hn⟩ := q.shortest (q.move (M.travel a) (q.exp b))
  rw [← q.sep] at hn
  have hl : ‖c‖ ≤ ‖a‖ + ‖b‖ := by
    rw [hn]
    apply (dist_triangle _ q.o _).trans
    rw [dist_comm _ q.o,(d.near (-a) (by rw [norm_neg]; linarith [norm_nonneg b])).1,
      (d.near b (by linarith [norm_nonneg a])).1,norm_neg]
  obtain ⟨-,he,hs⟩ := d.near c (hl.trans_lt h)
  have eq : M.point c = M.travel a (M.point b) := by
    rw [← q.image,hc,q.action (M.travel_mem a),q.image]
  unfold mix
  rw [← eq,he]
  exact ⟨rfl,hn,hl,hs⟩

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
