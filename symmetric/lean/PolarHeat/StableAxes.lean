/-
A uniform endpoint bound on a dense set of regular axes.
-/
import PolarHeat.RadialMetric
import PolarHeat.OpenFlats

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame
variable {v : V}

lemma JacobiFrame.upper (J : JacobiFrame R) (x : V) (w : J.E) : J.form x w ≤ ‖w‖^2 := by
  rw [J.resolve,form]
  refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)

namespace RadialMetric
variable (D : RadialMetric R T)

/-- On a dense set of axes we have the same local bound at every nearby
axis. This only uses the pointwise Jacobi expansion and the continuity
of the flat. -/
def Stable (v : V) : Prop :=
  ∃ ρ > (0 : ℝ), ∀ᶠ u in 𝓝 v, ∀ z : D.J.E, ‖z - D.J.axis u‖ < ρ →
    dist (D.endpoint z) (T.chart u) ≤ 2 * ‖z - D.J.axis u‖

theorem dense_stable [FiniteDimensional ℝ V] (q : CentralForm R L) :
    Dense {v | Free R v ∧ D.Stable v} := by
  let S := fun n : ℕ => ⋂ z : D.J.E,
    ({u | 1 / ((n:ℝ)+1) ≤ ‖z - D.J.axis u‖} ∪
      {u | dist (D.endpoint z) (T.chart u) ≤ 2 * ‖z - D.J.axis u‖})
  have hc (n) : IsClosed (S n) := by
    have := T.continuous
    exact isClosed_iInter fun z => (isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le (by fun_prop) (by fun_prop))
  have hs : ⋃ n, S n = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (D.jacobi u 1 one_pos)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    refine Set.mem_iUnion.mpr ⟨n,Set.mem_iInter.mpr fun z => ?_⟩
    by_cases hz : 1 / ((n:ℝ)+1) ≤ ‖z - D.J.axis u‖
    · exact Or.inl hz
    right
    have h1 := (abs_le.mp (h (y := z - D.J.axis u)
      (by rw [dist_zero_right]; exact (not_le.mp hz).trans hn))).2
    rw [add_sub_cancel] at h1
    change dist (D.endpoint z) (T.chart u) ≤ 2 * ‖z - D.J.axis u‖
    nlinarith [D.J.upper u (z - D.J.axis u),norm_nonneg (z - D.J.axis u)]
  refine ((Harmonic.free_dense q).inter_of_isOpen_right
    (dense_iUnion_interior_of_closed hc hs) (isOpen_iUnion fun _ => isOpen_interior)).mono ?_
  rintro v ⟨hf,hv⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hv
  refine ⟨hf,_,show 0 < 1 / ((n:ℝ)+1) by positivity,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hn] with u hu z hz
  exact (Set.mem_iInter.mp hu z).resolve_left (not_le.mpr hz)

end RadialMetric
end
end PolarHeat
