/-
Conjugation of arbitrary length competitors and local minimization of all short exponentials.
-/
import ClassicalGroups.SpectrumLimit
import MatrixHeat.Lengths

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


variable {g : ℝ → Mat n} {L : ℝ}

theorem ad_in (U : unitary (Mat n)) (h : X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ad U X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  obtain ⟨h,h'⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
  constructor
  · exact (unitary (Mat n)).mul_mem ((unitary (Mat n)).mul_mem U.property h) (star U).property
  rw [ad_eq,Matrix.det_mul,Matrix.det_mul,h',mul_one,← Matrix.det_mul,U.property.2,Matrix.det_one]

theorem right_velocity (h : VelocityAt g X s) (V : Mat n) :
    VelocityAt (fun a => g a * V) (X * V) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (h i k).mul_const (V k j)

theorem ad_length (U : unitary (Mat n)) (h : HasLength g L) :
    HasLength (fun a => ad U (g a)) L := by
  obtain ⟨hg,hc,S,ℓ,hℓ,h0,h1,hd⟩ := h
  refine ⟨fun r hr => ad_in U (hg r hr),?_,S,ℓ,hℓ,h0,h1,?_⟩
  · intro i j
    simp only [ad_eq,Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ =>
      (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hc l k)).mul continuousOn_const
  intro r hr hs
  obtain ⟨V,hv,he⟩ := hd r hr hs
  refine ⟨_,right_velocity (hv.left U.val) (star U.val),?_⟩
  rw [speed_right (show star U.val ∈ unitary (Mat n) from (star U).property),speed_left U.property]
  exact he

local instance ratLength : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ _

theorem ad_exp (U : unitary (Mat n)) (X : Mat n) :
    NormedSpace.exp (ad U X) = ad U (NormedSpace.exp X) :=
  (ad_iff _ _ _).mpr (SemiconjBy.exp_right (show SemiconjBy U.val X (ad U X) from
    (from_ad U X).symm)).eq.symm

theorem ad_min (U : unitary (Mat n)) (h : Minimizing X) : Minimizing (ad U X) := by
  intro a b ha hab hb
  obtain ⟨hl,hg⟩ := h a b ha hab hb
  simp only [← map_smul,ad_exp,show cost (ad U X) = cost X from cost_conj U X]
  refine ⟨ad_length U hl,fun g L hx hf ht => hg _ _ (ad_length (star U) hx) ?_ ?_⟩
  · rw [hf,back]
  rw [ht,back]

theorem short (n : ℕ) : ∀ᶠ X : Mat n in 𝓝 0, Tangent X → Minimizing X := by
  filter_upwards [Metric.tendsto_nhds.mp (spectrum_small n) _ (show (0:ℝ) < 1/2 by norm_num)]
    with X hx
  intro ht
  obtain ⟨⟨U,hu⟩,he⟩ := spectrum_spec ht
  rw [dist_zero_right] at hx
  have hw : Width (spectrum X) := by
    refine ⟨0,fun i => ?_⟩
    simpa [Real.norm_eq_abs,abs_le] using
      (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp hx.le i
  exact hu ▸ ad_min U (minimizing he hw)


theorem ad_norm (U : unitary (Mat n)) (X : Mat n) : ‖ad U X‖ = ‖X‖ := by
  rw [ad_eq,show star U.val = (star U).val from rfl,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem sheet_small (L : Law F S) {p : Mat n → Prop} (h : ∀ᶠ X in 𝓝 0, p X) :
    ∀ᶠ s in 𝓝 0, ∀ X ∈ sheet L s, p X := by
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp h
  have he : Tendsto (fun s => L.r s • axis S) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using L.vanishes.smul_const (axis S)
  filter_upwards [Metric.tendsto_nhds.mp he ε hε] with s hs
  rintro _ ⟨U,rfl⟩
  apply hh
  rwa [Metric.mem_ball,dist_zero_right,ad_norm,← dist_zero_right]

def patch (b : Fin n) (X : Mat n) (h : Tangent X) : SU n :=
  scalar b 1 * Turns.ray X h.path 1

theorem distance_patch (b : Fin n) (h : Tangent X) (hm : Minimizing X) :
    MatrixHeat.distance (scalar b 1) (patch b X h) = √(cost X) := by
  have hz : Turns.ray X h.path 0 = 1 := by
    apply Subtype.ext
    change NormedSpace.exp ((0:ℝ) • X) = 1
    rw [zero_smul,NormedSpace.exp_zero]
  simpa only [hz,mul_one,sub_zero,one_mul] using!
    distance_segment (scalar b 1) h.path hm le_rfl zero_le_one le_rfl
end
end HeatKernel.FirstFoot.Branches
