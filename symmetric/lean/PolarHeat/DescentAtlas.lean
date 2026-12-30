/-
Charts on the quotient obtained by lifting to a normal ball upstairs.
-/
import PolarHeat.DescentOrigin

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

variable {Y : Type} [MetricSpace Y] {p : X → Y} {v w : T} {y : Y}
open Set Metric Riemann

namespace Descent
variable {q} (c : q.Descent p)
open Bundle Manifold
open scoped Manifold
variable [CompactSpace X]

def sheet (u : T) := c.cover.2.1.isLocalHomeomorph.localInverseAt (q.exp u)

def patch (u : T) : OpenPartialHomeomorph Y T :=
  (c.sheet u).trans ((q.move (M.travel u)).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    c.d.origin)

omit [CompactSpace X] in
lemma sheet_back (u : T) : ⇑(c.sheet u).symm = p :=
  c.cover.2.1.isLocalHomeomorph.localInverseAt_symm _

lemma patch_inv (u v : T) : (c.patch u).symm v = p (q.move (M.travel u) (q.exp v)) := by
  change (c.sheet u).symm _ = _
  rw [c.sheet_back]
  rfl

lemma source (u : T) : p (q.exp u) ∈ (c.patch u).source := by
  have hi : q.exp u ∈ (c.sheet u).target :=
    c.cover.2.1.isLocalHomeomorph.self_mem_localInverseAt_target
  refine ⟨c.cover.2.1.isLocalHomeomorph.apply_self_mem_localInverseAt_source,mem_univ _,?_⟩
  have he := (c.sheet u).right_inv hi
  rw [c.sheet_back] at he
  change (q.move (M.travel u)).symm (c.sheet u (p (q.exp u))) ∈ ball q.o c.d.r
  rw [he,← q.shift_pole u,IsometryEquiv.symm_apply_apply]
  exact mem_ball_self c.d.pos

lemma origin_value (u : T) : c.patch u (p (q.exp u)) = 0 := by
  have h₀ : (0:T) ∈ (c.patch u).target := by
    refine ⟨⟨mem_ball_self c.d.pos,mem_univ _⟩,?_⟩
    change q.move (M.travel u) (q.exp 0) ∈ (c.sheet u).target
    rw [q.zero,q.shift_pole]
    exact c.cover.2.1.isLocalHomeomorph.self_mem_localInverseAt_target
  simpa only [c.patch_inv,q.zero,q.shift_pole] using (c.patch u).right_inv h₀

omit [CompactSpace X] in
include c in
lemma hits (y : Y) : ∃ u, p (q.exp u) = y := by
  obtain ⟨x,rfl⟩ := c.cover.1 y
  obtain ⟨u,rfl,_⟩ := q.shortest x
  exact ⟨u,rfl⟩

def rep (y : Y) := (c.hits y).choose

omit [CompactSpace X] in
lemma represents (y : Y) : p (q.exp (c.rep y)) = y := (c.hits y).choose_spec

abbrev atlas : ChartedSpace T Y where
  atlas := range c.patch
  chartAt y := c.patch (c.rep y)
  mem_chart_source y := by simpa only [c.represents] using c.source (c.rep y)
  chart_mem_atlas y := ⟨c.rep y,rfl⟩

lemma center (y : Y) : letI := c.atlas
    chartAt T y y = 0 := by
  simpa only [c.represents] using! c.origin_value (c.rep y)

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
