/-
The exceptional edge rows with zero height also have zero change, in all three diagrams.
-/
import PolarHeat.EdgeStratum
import PolarHeat.StratumEarly
import PolarHeat.ExceptionalLattice

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Exceptional
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Stratum Face
open Riemann (StarFlow)
open scoped ContDiff

variable {G : ℝ → V → ℝ}

variable {n : ℕ} {u : Fin n → V} {w : Fin n → V} {e : Position n} {l : Row n} {T : Table n} {r m : ℝ}

lemma Position.Valid.zero (h : e.Valid) (hb : e.bounded l) (hz : e.height l = 0) :
    e.change l = 0 := by
  have he := (add_eq_zero_iff_of_nonneg (mul_nonneg h.upos.le hb.1)
    (mul_nonneg h.vpos.le hb.2.2.1)).mp hz
  rw [Position.change,(mul_eq_zero.mp he.1).resolve_left h.upos.ne',
    (mul_eq_zero.mp he.2).resolve_left h.vpos.ne',mul_zero,mul_zero,sub_zero]

lemma Frame.zero_tangent (h : Frame r u w) (hv : e.Valid) (hb : e.bounded l) :
    preservesZero (e.point w) (e.direction w) (combine u l) := by
  intro he
  rw [h.row_point] at he
  have hh : e.height l = 0 := by
    have hw := (div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast hv.npos.ne')
    exact_mod_cast (mul_eq_zero.mp hw).resolve_left h.pos.ne'
  rw [h.row_direction,hv.zero hb hh]
  simp

variable (c : Certified T) (a : Diagram r u) (h : Restricted r m u R)
    (p : CentralForm R (corootSpan R))
include c a h p

omit [Fintype ι] in
theorem Certified.line :
    Line R (T.e.point (weights T u)) (T.e.direction (weights T u)) := by
  have g := a.toData c.checked c.orbits (a.central h p)
  refine of_edge p (by
    rw [a.lattice_eq h]
    exact g.toFrame.edge g.toRoots c.checked.edge c.checked.bounds) ?_
  intro i
  obtain ⟨j,hj⟩ := (h.indices _).mp ⟨i,.inl rfl⟩
  rw [c.orbits.support_eq] at hj
  intro hi
  have hv : preservesZero (T.e.point (weights T u)) (T.e.direction (weights T u))
      (r • (R i).a) := by
    obtain ⟨l,hl,he|he⟩ := hj
    · rw [he]
      exact g.toFrame.zero_tangent c.checked.edge (c.checked.bounds l hl)
    rw [he]
    exact ((zero_test _ _).symm _).mpr (g.toFrame.zero_tangent c.checked.edge
      (c.checked.bounds l hl))
  have hh := hv (by rw [real_inner_smul_left,hi,mul_zero])
  rw [real_inner_smul_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left a.pos.ne'

omit p in
theorem Certified.finite_of_formula [FiniteDimensional ℝ V] [DiscreteTopology (corootSpan R)]
    (k : StarFlow R G) (hk : RegularKernel (corootSpan R) G)
    (j : ∀ q d, Line R q d → Formula R G q d) : (good (corootSpan R) G).Finite := by
  have hh := a.toData c.checked c.orbits (a.central h k.central)
  have he := c.line a h k.central
  have hc : CentralTests R (corootSpan R) (lattice u) := by
    rw [← a.lattice_eq h]
    exact CentralTests.self _ _
  refine (c.contact a (a.central h k.central) hc).2.finite hk
    ((j _ _ he).early k he ?_ (.inl (c.initial_ne a h)))
  rw [real_inner_comm]
  exact hh.orthogonal c.checked
end
end PolarHeat.Exceptional
