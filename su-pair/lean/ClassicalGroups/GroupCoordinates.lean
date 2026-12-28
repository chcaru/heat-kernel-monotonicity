/-
Ambient analytic coordinates for the actual special unitary group near the chosen center.
-/
import ClassicalGroups.LocalOrbit
import MetricHeat.Neighborhood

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

variable {g a : SU n}


def push (b : Fin n) (X : Mat n) := (scalar b 1).val * NormedSpace.exp X

def pull (b : Fin n) (Y : Mat n) := logarithm (star (scalar b 1).val * Y)

@[simp] theorem push_zero (b : Fin n) : push b 0 = (scalar b 1).val := by simp [push]

@[simp] theorem pull_base (b : Fin n) : pull b (scalar b 1).val = 0 := by
  rw [pull,left_unit,MetricHeat.log_one]

theorem patch_val (b : Fin n) (h : Tangent X) : (patch b X h).val = push b X := by
  change _ * NormedSpace.exp ((1:ℝ) • X) = _
  rw [one_smul]
  rfl

theorem push_mem (b : Fin n) (h : Tangent X) :
    push b X ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [← patch_val b h];exact (patch b X h).property

theorem left_chart (b : Fin n) : ∀ᶠ X in 𝓝 0, pull b (push b X) = X := by
  filter_upwards [log_near_zero] with X hx
  rw [pull,push,← mul_assoc,left_unit,one_mul,hx]

theorem push_smooth (b : Fin n) : ContDiff ℝ ω (push b) :=
  contDiff_const.mul (exp_ana n)

theorem pull_smooth (b : Fin n) : ContDiffAt ℝ ω (pull b) (scalar b 1).val := by
  have he : ContDiffAt ℝ ω logarithm (star (scalar b 1).val * (scalar b 1).val) := by
    rw [left_unit]
    exact log_analytic
  exact he.comp _ (contDiffAt_const.mul contDiffAt_id)

theorem right_chart (b : Fin n) :
    ∀ᶠ Y in 𝓝 (scalar b 1).val, push b (pull b Y) = Y ∧
      (Y ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔ Tangent (pull b Y)) := by
  let a := scalar b 1
  have hc : Tendsto (fun Y : Mat n => star a.val * Y) (𝓝 a.val) (𝓝 1) := by
    simpa only [left_unit] using (show Continuous (fun Y : Mat n => star a.val * Y) by
      fun_prop).tendsto a.val
  filter_upwards [hc.eventually exp_near_one,hc.eventually log_tangent] with Y he ht
  have hh : push b (pull b Y) = Y := by
    change a.val * NormedSpace.exp (logarithm (star a.val * Y)) = _
    rw [he,← mul_assoc,right_unit,one_mul]
  refine ⟨hh,fun h => ht ?_,fun h => hh ▸ push_mem b h⟩
  exact (a⁻¹ * (⟨Y,h⟩:SU n)).property


structure NormalCoords (b : Fin n) (X : Mat n) : Prop where
  left : ∀ᶠ Y in 𝓝 X, pull b (push b Y) = Y
  right : ∀ᶠ Y in 𝓝 (push b X), push b (pull b Y) = Y ∧
      (Y ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔ Tangent (pull b Y))
  analytic : ContDiffAt ℝ ω (pull b) (push b X)
  short : Tangent X → Minimizing X

theorem normal_coords (b : Fin n) : ∀ᶠ X in 𝓝 0, NormalCoords b X := by
  have he := (push_smooth b).continuous.tendsto 0
  rw [push_zero] at he
  filter_upwards [(left_chart b).eventually_nhds,he.eventually (right_chart b).eventually_nhds,
    he.eventually ((pull_smooth b).eventually (by simp)),short n] with X hl hr ha hs
  exact ⟨hl,hr,ha,hs⟩

theorem push_eq (h : NormalCoords b X) (g : NormalCoords b Y) :
    push b X = push b Y ↔ X = Y :=
  ⟨fun he => h.left.self_of_nhds.symm.trans ((congrArg (pull b) he).trans g.left.self_of_nhds),
   congrArg _⟩

theorem pull_cont (b : Fin n) :
    Tendsto (fun g : SU n => pull b g.val) (𝓝 (scalar b 1)) (𝓝 0) := by
  simpa only [pull_base] using!
    (pull_smooth b).continuousAt.tendsto.comp (continuous_subtype_val.tendsto (scalar b 1))
end
end HeatKernel.FirstFoot.Branches
