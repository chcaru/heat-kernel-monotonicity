/-
An excluded torus admits a single complete geodesic whose unit segment minimizes and rises at all late times.
-/
import PolarHeat.PaperQuantifiers
import PolarHeat.FlatFailure

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
theorem flat_geodesic {x : E} (hx : InCell L x) :
    Geodesic ‖x‖ (fun s : ℝ => proj L (s • x)) := by
  refine fun t => ⟨1/2,by norm_num,?_⟩
  intro a ha b hb
  have hh (s : ℝ) (hs : s ∈ Metric.ball t (1/2)) :
      s-t+1/2 ∈ Set.Icc (0:ℝ) 1 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    constructor <;> linarith
  have hd := segment_dist hx (hh a ha) (hh b hb)
  rw [dist_eq_norm,← map_sub,← sub_smul,show a-t+1/2-(b-t+1/2) = a-b by ring] at hd
  rw [dist_eq_norm,← map_sub,← sub_smul]
  exact hd

theorem fixed_flat {K : ℝ → Flat L → Flat L → ℝ} (hk : Canonical K) (hn : ¬FlatList L) :
    FixedRise K := by
  letI := borel (Flat L)
  haveI : BorelSpace (Flat L) := ⟨rfl⟩
  haveI := FlatLaw.compact L
  obtain ⟨x,hx,h₀,hr⟩ := flat_ray_rise hn
  have hd : dist (proj L ((0:ℝ) • x)) (proj L ((1:ℝ) • x)) = ‖x‖ := by
    rw [zero_smul,one_smul,map_zero,dist_zero_left,cell_dist.mp hx]
  refine ⟨_,?_,segment_lift hx,hd.symm ▸ norm_pos_iff.mpr h₀,?_⟩
  · rw [hd]
    exact flat_geodesic hx
  obtain ⟨F,hF,hh⟩ := FlatLaw.exists_intrinsic L
  obtain ⟨T,hT⟩ := eventually_atTop.1 hr
  refine ⟨max T 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t ht
  have hp : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  obtain ⟨d,hd,h₁⟩ := hT t ((le_max_left _ _).trans ht)
  obtain ⟨C,hC,h₂⟩ := hh _ hp
  refine ⟨_,mul_pos hC hd,?_⟩
  simp only [Walk.Heat.unique hk hF hp,h₂]
  apply (h₁.const_mul C).congr_of_eventuallyEq
  filter_upwards with s
  exact congrArg (C * ·) (descended_eq (flat_periodic _ _) (by simp))

theorem flat_metric (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∃ K, Canonical (X := Flat L) K) ∧ ∀ K, Canonical (X := Flat L) K →
      Equivalent K (FlatList L) ∧ (¬FlatList L → {t | Good K t}.Finite ∧ FixedRise K) := by
  obtain ⟨ex,h⟩ := flat_complete L
  refine ⟨ex,fun K hk => ?_⟩
  have he := equivalent_of_tfae (h K hk).1
  exact ⟨he,fun hn => ⟨he.finite hn,fixed_flat hk hn⟩⟩

end
end PolarHeat.Riemann
