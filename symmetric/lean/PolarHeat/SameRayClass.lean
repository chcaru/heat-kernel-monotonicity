/-
At coroot periods all radial paths with a given endpoint are homotopic, including at singular points.
-/
import PolarHeat.NullPeriods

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
variable [CompactSpace X] {v w z : T}

variable [FiniteDimensional ℝ T]

variable (hp : M.periods h ≤ corootSpan (M.roots h))
include hp

theorem endpoint_class (a : F) (he : q.exp a = q.exp w) : q.Related a w := by
  let s := Slice.endpoint h a
  have he' : M.point w = M.point a := by rw [← q.image,← q.image,he]
  have hw : w ∈ s.space := by
    have hh := M.odd_along (M.travel_mem w) (M.travel_commute (Commute.refl (M.P w)))
    rw [M.same_symmetry (M.travel_mem w) (M.travel_mem a) he'] at hh
    exact hh
  obtain ⟨U,hu,ha⟩ := s.polar h hw
  have hh := q.related_isotropy (v := w) s.group s.conn (by rw [he'];exact s.fixes) hu
  let b : F := ⟨M.action U w,ha⟩
  have hv : a-b ∈ M.periods h := (M.period_diff h _ _).mpr (by
    rw [← q.image,← q.image,he]
    exact congrArg q.b hh.same.symm)
  have hr : q.Related ((a-(a-b):F):T) a := q.coroot_null h (hp hv) a
  rw [sub_sub_cancel] at hr
  exact hr.symm.trans hh

theorem same_class (he : q.exp v = q.exp w) : q.Related v w := by
  obtain ⟨U,hu,ha⟩ := M.polar h v
  have hh := q.endpoint_class h hp (w := M.action U w) ⟨M.action U v,ha⟩
    (by dsimp only; rw [q.natural hu,q.natural hu,he])
  have ht := hh.rotate (M.K_inv hu)
  dsimp only at ht
  rwa [M.fullK.undo hu,M.fullK.undo hu] at ht

end Orbit
end SymmetricPair
end
end PolarHeat
