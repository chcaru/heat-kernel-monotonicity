/-
Use a two-sided nearest edge and its vanishing root evaluations to recognize a stratum.
-/
import PolarHeat.StratumLine
import PolarHeat.OpenEdge
import PolarHeat.CellInterior
import PolarHeat.RootLattices

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def preservesZero (q d a : V) : Prop := ⟪a,q⟫ = 0 → ⟪a,d⟫ = 0

lemma zero_test (q d : V) : RootTest (preservesZero q d) := by
  constructor <;> simp [preservesZero]

omit [Fintype ι] in
theorem of_edge (h : CentralForm R L) (he : Exceptional.Edge L q d)
    (hz : ∀ i, preservesZero q d (R i).a) : Line R q d := by
  have hb := h.strip_bound he.cell
  refine ⟨hb,?_⟩
  intro i hi
  have hu : ∀ᶠ t in 𝓝 (0:ℝ),
      |⟪(R i).a,q⟫ + t * ⟪(R i).a,d⟫| ≤ 1 := by
    filter_upwards [he] with t ht
    simpa only [inner_add_right,real_inner_smul_right] using h.strip_bound ht i
  by_cases hq : ⟪(R i).a,q⟫ = 0
  · exact hz i hq
  have ha : |⟪(R i).a,q⟫| = 1 :=
    (hb i).eq_or_lt.resolve_right fun hl => Triple.active.sin ⟨abs_pos.mpr hq,hl⟩ hi
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with ha|ha
  · refine foot_zero continuousAt_const ?_
    exact hu.mono fun _ ht => by linarith [(abs_le.mp ht).2]
  apply neg_eq_zero.mp
  refine foot_zero continuousAt_const ?_
  exact hu.mono fun t ht => by rw [mul_neg];linarith [(abs_le.mp ht).1]

lemma Line.zero_shift (e : Line R q d) {c : ℝ}
    (h : ∀ y, linearTerm R q d y = c * ⟪y,d⟫) : shift R q d = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [h,e.incident i (.inr (mem_filter.mp hi).2),mul_zero,mul_zero]
end
end PolarHeat.Stratum
