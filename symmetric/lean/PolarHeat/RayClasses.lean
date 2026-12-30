/-
Equivalence of radial paths up to homotopy relative to their common endpoints.
-/
import PolarHeat.ShortInterpolation
import PolarHeat.CompactContraction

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

def radialPath (v : T) : Path q.o (q.exp v) where
  toFun t := q.exp ((t:ℝ) • v)
  continuous_toFun := q.exp_cont.comp (continuous_subtype_val.smul continuous_const)
  source' := by change q.exp ((0:ℝ) • v) = _;rw [zero_smul,q.zero]
  target' := by change q.exp ((1:ℝ) • v) = _;rw [one_smul]

def Related (v w : T) := ∃ h : q.exp v = q.exp w, (q.radialPath v).Homotopic ((q.radialPath w).cast rfl h)

namespace Related
variable {q}

theorem same (h : q.Related v w) : q.exp v = q.exp w := h.choose

theorem paths (h : q.Related v w) (e : q.exp v = q.exp w) :
    (q.radialPath v).Homotopic ((q.radialPath w).cast rfl e) := h.choose_spec

theorem refl (q : M.Orbit X) (v : T) : q.Related v v := ⟨rfl,.refl _⟩

theorem symm (h : q.Related v w) : q.Related w v :=
  ⟨h.same.symm,(h.paths h.same).symm.pathCast rfl h.same.symm⟩

theorem trans (h : q.Related v w) (g : q.Related w z) : q.Related v z :=
  ⟨h.same.trans g.same,(h.paths h.same).trans ((g.paths g.same).pathCast rfl h.same)⟩

theorem rotate (h : q.Related v w) (hu : U ∈ M.K) :
    q.Related (M.action U v) (M.action U w) := by
  have ho : q.o = q.move U q.o := q.inj (by rw [q.action hu.1,q.center,hu.2])
  have e : q.exp (M.action U v) = q.exp (M.action U w) := by rw [q.natural hu,q.natural hu,h.same]
  refine ⟨e,?_⟩
  let f : C(X,X) := ⟨q.move U,(q.move U).continuous⟩
  have he := ((h.paths h.same).map f).pathCast ho (q.natural hu v)
  convert he using 1
  · ext t
    change q.exp ((t:ℝ) • M.action U v) = q.move U (q.exp ((t:ℝ) • v))
    rw [← map_smul,q.natural hu]
  ext t
  change q.exp ((t:ℝ) • M.action U w) = q.move U (q.exp ((t:ℝ) • w))
  rw [← map_smul,q.natural hu]

end Related
end Orbit
end SymmetricPair
end
end PolarHeat
