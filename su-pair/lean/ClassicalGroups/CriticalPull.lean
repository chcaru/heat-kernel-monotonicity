/-
The full variational definition of stationarity via all differentiable group paths.
-/
import ClassicalGroups.GroupCoordinates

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


def Critical (t : ℝ) (g : SU n) : Prop :=
  ∀ f : ℝ → SU n, f 0 = g → DifferentiableAt ℝ (fun u => (f u).val) 0 →
    HasDerivAt (fun u => Weyl.density t (f u)) 0 0

theorem patch_density (b : Fin n) (t s : ℝ) (hx : Tangent X) :
    (centralHeat b t s).val X = Weyl.density (time t s) (patch b X hx) := by
  change (MatrixHeat.field _ _ (push b X)).re = _
  rw [← patch_val b hx,field_value _ (time_pos _ _),Complex.ofReal_re]

theorem to_profile (hx : Tangent X) (h : Critical (time t s) (patch b X hx)) :
    (centralHeat b t s).Stationary X := by
  intro Y hy
  let f := fun u : ℝ => patch b (X+u • Y)
    ((directions n).add_mem hx ((directions n).smul_mem u hy))
  have he : (fun u => (f u).val) = fun u => push b (X+u • Y) := funext fun _ => patch_val _ _
  have h0 : f 0 = patch b X hx := by
    apply Subtype.ext
    change (fun u => (f u).val) 0 = _
    rw [he,patch_val]
    simp
  have hd : DifferentiableAt ℝ (fun u => (f u).val) 0 := by
    rw [he]
    exact ((push_smooth b).differentiable (by simp) _).comp _ (by fun_prop)
  have eq : (fun u => Weyl.density (time t s) (f u)) =
      (fun u => (centralHeat b t s).val (X+u • Y)) :=
    funext fun _ => (patch_density b t s _).symm
  have hg := h f h0 hd
  rw [eq] at hg
  exact ((centralHeat b t s).along X Y).unique hg

theorem from_profile (hc : NormalCoords b X) (hx : Tangent X)
    (h : (centralHeat b t s).Stationary X) : Critical (time t s) (patch b X hx) := by
  intro f h0 hf
  let v := fun u => (f u).val
  let w := pull b ∘ v
  have hv : v 0 = push b X := by simp only [v,h0,patch_val]
  have hw : w 0 = X := by rw [show w 0 = pull b (v 0) from rfl,hv,hc.left.self_of_nhds]
  have hc' : ContDiffAt ℝ ω (pull b) (v 0) := by rw [hv];exact hc.analytic
  have hd : DifferentiableAt ℝ w 0 := (hc'.differentiableAt (by simp)).comp 0 hf
  have hv' : Tendsto v (𝓝 0) (𝓝 (push b X)) := by rw [← hv];exact hf.continuousAt
  have ht := hv'.eventually hc.right
  have ht' (u : ℝ) (hu : push b (w u) = v u ∧
      (v u ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔ Tangent (w u))) : Tangent (w u) :=
    hu.2.mp (f u).property
  have hy : Tangent (deriv w 0) :=
    Velocity.tangent (A := {Y | Tangent Y}) ⟨w,hw,hd.hasDerivAt,ht.mono ht'⟩ (fun _ e => e)
  have ha := ((centralHeat b t s).smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
    hd.hasDerivAt
  rw [hw,h _ hy] at ha
  apply ha.congr_of_eventuallyEq
  filter_upwards [ht] with u hu
  change Weyl.density _ _ = (centralHeat b t s).val (w u)
  rw [patch_density _ _ _ (ht' u hu)]
  exact congrArg _ (Subtype.ext (by rw [patch_val];exact hu.1.symm))


theorem critical_patch (t s : ℝ) (hc : NormalCoords b X) (hx : Tangent X) :
    Critical (time t s) (patch b X hx) ↔ X ∈ (centralHeat b t s).locus :=
  ⟨fun h => ⟨hx,to_profile hx h⟩,fun h => from_profile hc hx h.2⟩

theorem critical_pull (b : Fin n) :
    ∀ᶠ g in 𝓝 (scalar b 1), push b (pull b g.val) = g.val ∧ NormalCoords b (pull b g.val) ∧
      ∀ t s : ℝ, Critical (time t s) g ↔ pull b g.val ∈ (centralHeat b t s).locus := by
  filter_upwards [(continuous_subtype_val.tendsto (scalar b 1)).eventually (right_chart b),
    (pull_cont b).eventually (normal_coords b)] with g hr hn
  refine ⟨hr.1,hn,fun t s => ?_⟩
  have hx := hr.2.mp g.property
  have he : patch b (pull b g.val) hx = g := Subtype.ext ((patch_val _ _).trans hr.1)
  exact (congrArg (Critical (time t s)) he).symm.trans (propext (critical_patch t s hn hx)) |>.to_iff
end
end HeatKernel.FirstFoot.Branches
