/-
The folded torus [0,π] and its one-dimensional Weyl weights. Lebesgue
measure is pulled back to the compact interval including its endpoints.
-/
import ClassicalGroups.Parameters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

abbrev Angle := Set.Icc (0:ℝ) π

def arcMeasure : Measure Angle := Measure.comap Subtype.val volume

theorem arcMeasure_apply (S : Set Angle) :
    arcMeasure S = volume (Subtype.val '' S : Set ℝ) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume S

instance : IsFiniteMeasure arcMeasure := by
  constructor
  rw [arcMeasure_apply,Set.image_univ,Subtype.range_coe,Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

instance : Measure.IsOpenPosMeasure arcMeasure := by
  constructor
  intro U hu h
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x,hx⟩ := h
  rw [arcMeasure_apply]
  apply ne_of_gt
  have hx' : x.val ∈ closure (Set.Ioo (0:ℝ) π) := by rw [closure_Ioo pi_pos.ne]; exact x.property
  have hi := _root_.mem_closure_iff.mp hx' V hV hx
  refine lt_of_lt_of_le (IsOpen.measure_pos volume (hV.inter isOpen_Ioo) hi) (measure_mono ?_)
  exact fun a ha => ⟨⟨a,Set.Ioo_subset_Icc_self ha.2⟩,ha.1,rfl⟩

theorem arcIntegral (f : ℝ → ℝ) :
    (∫ a : Angle, f a ∂arcMeasure) = ∫ u in (0:ℝ)..π, f u := by
  rw [intervalIntegral.integral_of_le pi_pos.le,← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

def point (u : ℝ) := (1 + cos u)/2

@[simp] theorem point_zero : point 0 = 1 := by norm_num [point]
@[simp] theorem point_pi : point π = 0 := by norm_num [point]

@[fun_prop] theorem point_cont : Continuous point := by unfold point; fun_prop

theorem point_mem (u : ℝ) : point u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold point; linarith [neg_one_le_cos u], by unfold point; linarith [cos_le_one u]⟩

theorem point_deriv (u : ℝ) : HasDerivAt point (-sin u/2) u :=
  ((hasDerivAt_cos u).const_add 1).div_const 2

theorem point_even (u : ℝ) : point (-u) = point u := by simp [point]

theorem point_strict : StrictAntiOn point (Set.Icc 0 π) := by
  intro u hu v hv h
  unfold point
  linarith [strictAntiOn_cos hu hv h]

theorem point_surj {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ a : Angle, point a = x := by
  obtain ⟨l,h⟩ := hx
  refine ⟨⟨arccos (2*x-1),arccos_nonneg _, arccos_le_pi _⟩,?_⟩
  change (1+cos (arccos (2*x-1)))/2 = x
  rw [cos_arccos (by linarith) (by linarith)]
  ring

namespace Family

def weight : Family → ℝ → ℝ
  | .evenSO => fun _ => 1
  | .oddSO => fun u => 1 - cos u
  | .compactSp => fun u => 2 * sin u ^ 2

variable (G : Family)

@[fun_prop] theorem weight_cont : Continuous G.weight := by cases G <;> simp [weight] <;> fun_prop

theorem weight_nn (u : ℝ) : 0 ≤ G.weight u := by
  cases G
  · exact zero_le_one
  · exact sub_nonneg.mpr (cos_le_one _)
  · simp only [weight]; positivity

theorem weight_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 π) : 0 < G.weight u := by
  cases G
  · exact zero_lt_one
  · change 0 < 1 - cos u
    have h := strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ (Set.Ioo_subset_Icc_self hu) hu.1
    simpa using h
  · have := sin_pos_of_mem_Ioo hu
    simp only [weight]
    positivity


def primitive : Family → ℝ → ℝ
  | .evenSO => fun u => u
  | .oddSO => fun u => u - sin u
  | .compactSp => fun u => u - sin u * cos u

theorem primitive_deriv (u : ℝ) : HasDerivAt G.primitive (G.weight u) u := by
  cases G
  · exact hasDerivAt_id' _
  · exact (hasDerivAt_id' u).sub (hasDerivAt_sin u)
  · convert (hasDerivAt_id' u).sub ((hasDerivAt_sin u).mul (hasDerivAt_cos u)) using 1 <;> try rfl
    simp only [weight]
    nlinarith [sin_sq_add_cos_sq u]

theorem weight_total : (∫ a : Angle, G.weight a ∂arcMeasure) = π := by
  rw [arcIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => G.primitive_deriv x)
    (G.weight_cont.intervalIntegrable _ _)]
  cases G <;> simp [primitive]

def flux (u : ℝ) := G.weight u * (-sin u/2)

theorem flux_deriv (u : ℝ) :
    HasDerivAt G.flux (G.weight u * (G.alpha - (G.shift+1) * point u)) u := by
  have h := (hasDerivAt_sin u).neg.div_const 2
  cases G
  · convert (hasDerivAt_const u (1:ℝ)).mul h using 1 <;> try rfl
    simp [alpha,shift,point,weight]
    ring
  · convert ((hasDerivAt_cos u).const_sub 1).mul h using 1 <;> try rfl
    simp [alpha,shift,point,weight]
    nlinarith [sin_sq_add_cos_sq u]
  · convert (((hasDerivAt_sin u).pow 2).const_mul 2).mul h using 1 <;> try rfl
    simp [alpha,shift,point,weight]
    ring

theorem point_square (u : ℝ) : (-sin u/2)^2 = point u * (1-point u) := by
  unfold point
  nlinarith [sin_sq_add_cos_sq u]
end Family

end
end HeatKernel.ClassicalGroups
