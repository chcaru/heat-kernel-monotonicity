/-
The signed negative cases from the differentiated stratum formula, including B3.
-/
import PolarHeat.GrassmannianLimit
import PolarHeat.IrreducibleTable

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Stratum Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ}

variable {n : ℕ} {f : Fin (n+1) → V} {i j : Fin (n+1)} {r s l m : ℝ}

variable [FiniteDimensional ℝ V]
    (a : Family r s 0 m f R) (h : StarFlow R G)
include a h

theorem Family.early (hn : 2 ≤ n) (hd : n = 3 → 0 < s)
    (p : Formula R G (point f 1 2) (direction f 1 2)) :
    Early G (point f 1 2) (direction f 1 2) := by
  obtain ⟨hi,hj,he⟩ := two hn
  have e := a.line h.central hi hj he
  by_cases hz : ampSlope R (point f 1 2) (direction f 1 2) = 0
  · obtain ⟨rfl,ha⟩ := (a.model h.central).cancellation hn hd hi hj he hz
    obtain rfl := a.B3 rfl rfl ha
    rw [mul_one] at ha
    subst s
    exact (a.model h.central).cancelled h e p
  exact p.early h e (a.toChart.perpendicular hi hj he) (.inl hz)

omit a in
theorem Family.finite_of_formula [DiscreteTopology (corootSpan R)]
    (u : Family r s l m f R) (hk : RegularKernel (corootSpan R) G)
    (hn : ¬Listed f s l (corootSpan R)) (p : ∀ q d, Line R q d → Formula R G q d) :
    (good (corootSpan R) G).Finite := by
  have hc : CentralTests R (corootSpan R) (base f l) := by
    rw [← u.lattice h.central.toSimple];exact CentralTests.self _ _
  obtain ⟨hn',hl,hd,hq⟩ := (u.model h.central).alternative u.toRange hc hn
  subst l
  obtain ⟨hi,hj,he⟩ := two hn'
  have hh := u.toChart.foot hi hj he
  rw [← hq] at hh
  exact hh.finite hk (u.early h hn' hd (p _ _ (u.line h.central hi hj he)))
end
end PolarHeat.ClassicalType
