/-
The sum of squares on each polynomial space and its covariance under lifted isometries.
-/
import SpinCover.SpinFrame

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Level (n m : ℕ) := ↥(tower n m)

variable {m : ℕ}

def diffOp (n m : ℕ) : Tangent n →ₗ[ℝ] Module.End ℝ (Level n m) :=
  LinearMap.mk₂ ℝ (fun X f => ⟨field X f.val,field_mem f.property X⟩)
    (by
      intro X Y f
      obtain ⟨D,h⟩ := tower_first f.property
      apply Subtype.ext
      change field (X+Y) f.val = field X f.val + field Y f.val
      rw [(h X).1.eq,(h Y).1.eq,(h _).1.eq,map_add])
    (by
      intro c X f
      obtain ⟨D,h⟩ := tower_first f.property
      apply Subtype.ext
      change field (c • X) f.val = c • field X f.val
      rw [(h X).1.eq,(h _).1.eq,map_smul])
    (fun X f g => Subtype.ext (((tower_field f.property X).add (tower_field g.property X)).eq))
    (fun c X f => Subtype.ext (((tower_field f.property X).smul c).eq))

theorem diff_val (X : Tangent n) (f : Level n m) : (diffOp n m X f).val = field X f.val := rfl

def Frame.lap (a : Frame n) (f : Space n) : Space n :=
  ∑ i, field (a.V i) (field (a.V i) f)

def Frame.op (a : Frame n) (m : ℕ) : Module.End ℝ (Level n m) :=
  ∑ i, diffOp n m (a.V i) * diffOp n m (a.V i)

theorem Frame.op_val (a : Frame n) (f : Level n m) : (a.op m f).val = a.lap f.val := by
  simp only [op,LinearMap.sum_apply,Module.End.mul_apply,Submodule.coe_sum,diff_val,lap]

theorem Frame.lap_mem (a : Frame n) {f : Space n} (h : f ∈ tower n m) :
    a.lap f ∈ tower n m := (a.op_val ⟨f,h⟩) ▸ (a.op m ⟨f,h⟩).property

theorem Frame.invariant (a : Frame n) (φ : Change n) {f : Space n} (h : f ∈ tower n m) :
    ∑ i, field (φ.orth.adj (a.V i)) (field (φ.orth.adj (a.V i)) f) = a.lap f := by
  have hh := a.trace (W := Module.End ℝ (Level n m)) ((LinearMap.mul ℝ _).compl₁₂ (diffOp n m) (diffOp n m)) φ
  have he := congrArg (fun T : Module.End ℝ (Level n m) => (T ⟨f,h⟩).val) hh
  simp only [LinearMap.sum_apply,Submodule.coe_sum] at he
  exact he

theorem Frame.covariant (a : Frame n) (φ : Change n) (hn : 0 < n) (he : Even n)
    {f : Space n} (h : f ∈ tower n m) : a.lap (φ.pull f) = φ.pull (a.lap f) := by
  rw [← a.invariant φ h,map_sum,lap]
  refine sum_congr rfl fun i _ => ?_
  rw [(φ.intertwine hn he (tower_field h (φ.orth.adj (a.V i)))).eq,
    (φ.intertwine hn he (tower_field (field_mem h _) (φ.orth.adj (a.V i)))).eq]
end
end HeatKernel.Spin
