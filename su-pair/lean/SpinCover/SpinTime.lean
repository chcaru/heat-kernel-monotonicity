/-
Stability of the heat equation under translation, reflection and spatial differentiation.
-/
import SpinCover.SpinEvolution

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {m k : ℕ} {a : Frame n} {u v : ℝ → Space n}

namespace Frame

variable {f g : Space n}

theorem lap_sub (a : Frame n) (hf : f ∈ tower n m) (hg : g ∈ tower n m) :
    a.lap (f-g) = a.lap f - a.lap g := by
  have he := congrArg Subtype.val (map_sub (a.op m) (⟨f,hf⟩ : Level n m) ⟨g,hg⟩)
  simp only [a.op_val,Submodule.coe_sub] at he
  exact he

theorem lap_add (a : Frame n) (hf : f ∈ tower n m) (hg : g ∈ tower n m) :
    a.lap (f+g) = a.lap f + a.lap g := by
  have he := congrArg Subtype.val (map_add (a.op m) (⟨f,hf⟩ : Level n m) ⟨g,hg⟩)
  simp only [a.op_val,Submodule.coe_add] at he
  exact he

theorem lap_smul (a : Frame n) (hf : f ∈ tower n m) (c : ℝ) :
    a.lap (c • f) = c • a.lap f := by
  have he := congrArg Subtype.val (map_smul (a.op m) c (⟨f,hf⟩ : Level n m))
  simp only [a.op_val,Submodule.coe_smul_of_tower] at he
  exact he

end Frame

namespace Flow

theorem raise (h : Flow a m u) (hk : m ≤ k) : Flow a k u :=
  ⟨fun t => tower_mono n hk (h.mem t),h.time⟩

theorem add (h : Flow a m u) (h' : Flow a m v) : Flow a m (fun t => u t + v t) := by
  refine ⟨fun t => (tower n m).add_mem (h.mem t) (h'.mem t),fun t g => ?_⟩
  rw [a.lap_add (h.mem t) (h'.mem t)]
  exact (h.time t g).add (h'.time t g)

theorem sub (h : Flow a m u) (h' : Flow a m v) : Flow a m (fun t => u t - v t) := by
  refine ⟨fun t => (tower n m).sub_mem (h.mem t) (h'.mem t),fun t g => ?_⟩
  rw [a.lap_sub (h.mem t) (h'.mem t)]
  exact (h.time t g).sub (h'.time t g)

theorem smul (h : Flow a m u) (c : ℝ) : Flow a m (fun t => c • u t) := by
  refine ⟨fun t => (tower n m).smul_mem c (h.mem t),fun t g => ?_⟩
  rw [a.lap_smul (h.mem t)]
  exact (h.time t g).const_mul c

theorem constant (a : Frame n) (m : ℕ) (c : ℝ) :
    Flow a m (fun _ => algebraMap ℝ (Space n) c) := by
  refine ⟨fun _ => tower_const m c,fun t g => ?_⟩
  have hz (X : Tangent n) : field X 0 = 0 := by
    simpa only [map_zero] using (HasField.const X 0).eq
  simp only [Frame.lap,(HasField.const _ c).eq,hz,sum_const_zero]
  exact hasDerivAt_const t c

theorem change (h : Flow a m u) (hn : 0 < n) (he : Even n) (φ : Change n) :
    Flow a m (fun t => φ.pull (u t)) := by
  refine ⟨fun t => φ.stable (h.mem t),fun t g => ?_⟩
  rw [a.covariant φ hn he (h.mem t)]
  exact h.time t (φ.F g)

theorem field_flow (h : Flow a m u) (hn : 0 < n) (he : Even n) (X : Tangent n) :
    Flow a m (fun t => field X (u t)) := by
  refine ⟨fun t => field_mem (h.mem t) X,fun t g => ?_⟩
  rw [← a.commutes hn he X (h.mem t)]
  exact through h.mem (a.lap_mem (h.mem t)) (h.time t) (diffOp n m X) g

end Flow
end
end HeatKernel.Spin
