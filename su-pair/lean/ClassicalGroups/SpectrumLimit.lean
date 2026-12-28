/-
A small skew matrix has small eigenangles in every diagonalization.
-/
import ClassicalGroups.ProjectorRank

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


open MetricHeat

theorem cost_cont (n : ℕ) : Continuous (Turns.cost (n := n)) := by
  unfold Turns.cost Matrix.trace
  simp only [Matrix.diag_apply]
  fun_prop

def spectrum (X : Mat n) : Vec n := by
  classical
  exact if h : Tangent X then (decompose h.1).choose else 0

theorem spectrum_spec (h : Tangent X) :
    X ∈ Orbit (generator (spectrum X)) ∧ ∑ i, spectrum X i = 0 := by
  have he : X ∈ Orbit (generator (spectrum X)) := by
    rw [spectrum,dif_pos h]
    exact (decompose h.1).choose_spec
  refine ⟨he,?_⟩
  obtain ⟨U,hu⟩ := he
  exact traceless.mp ((trace_conj U _).symm.trans ((congrArg Matrix.trace hu).symm.trans h.2))

theorem spectrum_bound (X : Mat n) :
    ‖spectrum X‖ ≤ √(cost X) / (2*π) := by
  by_cases h : Tangent X
  · rw [Orbit.cost (spectrum_spec h).1,square_cost,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity),mul_div_cancel_left₀ _ (by positivity)]
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f := fun j => (spectrum X j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ _))
  rw [spectrum,dif_neg h,norm_zero]
  positivity

theorem spectrum_small (n : ℕ) : Tendsto (spectrum (n := n)) (𝓝 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => norm_nonneg _) spectrum_bound)
  have h0 : cost (0:Mat n) = 0 := by simp [cost]
  simpa only [h0,sqrt_zero,zero_div] using ((cost_cont n).tendsto 0).sqrt.div_const (2*π)

theorem angle_critical (b : Fin n) (t s : ℝ) (h : Tangent X) :
    (centralHeat b t s).Stationary X ↔ (heat b t).Critical (s,spectrum X) := by
  obtain ⟨⟨U,hu⟩,hs⟩ := spectrum_spec h
  rw [← stationary_iff,gen,center_fix hs,← Profile.conjugate _ U (generator _),← hu]


theorem zero_critical (b : Fin n) (t s : ℝ) :
    (0:Mat n) ∈ (centralHeat b t s).locus := by
  refine ⟨(directions _).zero_mem,?_⟩
  have he := (stationary_iff b t (s,0)).mpr ((heat b t).scalar_critical (center_zero n))
  rw [gen_zero] at he
  exact he

theorem spectrum_zero (h : Tangent X) (he : center (spectrum X) = 0) : X = 0 := by
  obtain ⟨⟨U,hu⟩,hs⟩ := spectrum_spec h
  have hz : generator (spectrum X) = 0 := by
    rw [← center_fix hs,he]
    simpa [gen] using gen_zero n
  rw [hu,hz,map_zero]

def Listed (L : ListOf F) (s : ℝ) (X : Mat n) :=
  X = 0 ∨ ∃ S, ∃ hs : Small S, active (balanced S) s ∧ X ∈ sheet (L S hs) s

theorem matrix_list (h : Turning (heat b t)) (L : ListOf (heat b t)) :
    ∀ᶠ z : ℝ × Mat n in 𝓝 0,
      z.2 ∈ (centralHeat b t z.1).locus ↔ Listed L z.1 z.2 := by
  have he : Tendsto (fun z : ℝ × Mat n => (z.1,spectrum z.2)) (𝓝 0) (𝓝 (0:E n)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((spectrum_small n).comp (continuous_snd.tendsto _))
  have hu : ∀ᶠ s in 𝓝 0, ∀ S, ∀ hs : Small S, active (balanced S) s →
      ∀ X ∈ sheet (L S hs) s, Normal (centralHeat b t s) X (index n S.card s) := by
    simp only [Filter.eventually_all]
    exact fun S hs => (L S hs).normal h
  filter_upwards [he.eventually (local_list h L),
    (continuous_fst.tendsto (0:ℝ × Mat n)).eventually hu] with z hw hh
  constructor
  · rintro ⟨hx,hc⟩
    rcases hw.mp ((angle_critical b t _ hx).mp hc) with hz|⟨S,hs,ha,hr⟩
    · exact Or.inl (spectrum_zero hx hz)
    refine Or.inr ⟨S,hs,ha,?_⟩
    obtain ⟨ho,hv⟩ := spectrum_spec hx
    change center (spectrum z.2) = ray S _ at hr
    rw [center_fix hv] at hr
    rw [hr,axis_ray] at ho
    exact ho
  rintro (hx|⟨S,hs,ha,hy⟩)
  · rw [hx];exact zero_critical _ _ _
  exact (hh _ hs ha _ hy).stationary
end
end HeatKernel.FirstFoot.Branches
