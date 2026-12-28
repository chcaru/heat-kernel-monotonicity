/-
Point evaluations suffice to differentiate a curve in a finite polynomial space.
-/
import SpinCover.SpinLaplacian

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {m : ℕ}

def atPoint (m : ℕ) (g : GroupEl n) : Module.Dual ℝ (Level n m) :=
  (ContinuousMap.evalCLM ℝ g).toLinearMap.comp (tower n m).subtype

theorem eval_top {W : Submodule ℝ (Module.Dual ℝ (Level n m))}
    (h : ∀ g, atPoint m g ∈ W) : W = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro l hl
  obtain ⟨f,rfl⟩ := (Module.evalEquiv ℝ _).surjective l
  have hf : f = 0 := by
    apply Subtype.ext
    exact ContinuousMap.ext fun g => (Submodule.mem_dualAnnihilator _).mp hl (atPoint m g) (h g)
  rw [hf,map_zero]
  exact Submodule.zero_mem _

theorem dual_deriv {f : ℝ → Level n m} {v : Level n m} {s : ℝ}
    (h : ∀ g, HasDerivAt (fun t => (f t).val g) (v.val g) s)
    (l : Module.Dual ℝ (Level n m)) : HasDerivAt (fun t => l (f t)) (l v) s := by
  let W : Submodule ℝ (Module.Dual ℝ (Level n m)) :=
    { carrier := {k | HasDerivAt (fun t => k (f t)) (k v) s}
      zero_mem' := hasDerivAt_const s (0:ℝ)
      add_mem' := fun {k j} hk hj => HasDerivAt.add hk hj
      smul_mem' := fun c k hk => HasDerivAt.const_mul c hk }
  have he : W = ⊤ := eval_top h
  change l ∈ W
  rw [he]
  exact Submodule.mem_top

theorem through {f : ℝ → Space n} {v : Space n} {s : ℝ}
    (hf : ∀ t, f t ∈ tower n m) (hv : v ∈ tower n m)
    (h : ∀ g, HasDerivAt (fun t => f t g) (v g) s)
    (L : Module.End ℝ (Level n m)) (g : GroupEl n) :
    HasDerivAt (fun t => (L ⟨f t,hf t⟩).val g) ((L ⟨v,hv⟩).val g) s :=
  dual_deriv (f := fun t => ⟨f t,hf t⟩) (v := ⟨v,hv⟩) h ((atPoint m g).comp L)

theorem Frame.commutes (a : Frame n) (hn : 0 < n) (he : Even n)
    (X : Tangent n) {f : Space n} (h : f ∈ tower n m) :
    field X (a.lap f) = a.lap (field X f) := by
  let R (t : ℝ) := Change.right (move X t)
  have hh := through (f := fun t => (R t).pull f)
    (fun t => (R t).stable h) (field_mem h X) (tower_field h X).at_zero (a.op m)
  apply ContinuousMap.ext
  intro g
  have hg := hh g
  simp only [a.op_val,a.covariant _ hn he h] at hg
  exact ((tower_field (a.lap_mem h) X).at_zero g).unique hg
end
end HeatKernel.Spin
