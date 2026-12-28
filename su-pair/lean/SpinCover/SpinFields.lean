/-
Continuous invariant directional derivatives, characterized on the full one-parameter subgroups.
-/
import SpinCover.SpinExchange

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Space (n : ℕ) := C(GroupEl n,ℝ)

def HasField (f : Space n) (X : Tangent n) (u : Space n) :=
  ∀ g : GroupEl n, ∀ s : ℝ, HasDerivAt (fun t => f (g * move X t)) (u (g * move X s)) s

def field (X : Tangent n) (f : Space n) : Space n :=
  ContinuousMap.mkD (fun g => deriv (fun t => f (g * move X t)) 0) 0

namespace HasField

variable {f g u v : Space n} {X : Tangent n}

theorem at_zero (h : HasField f X u) (a : GroupEl n) :
    HasDerivAt (fun t => f (a * move X t)) (u a) 0 := by
  simpa only [move_zero,mul_one] using h a 0

theorem eq (h : HasField f X u) : field X f = u := by
  have he : (fun g => deriv (fun t => f (g * move X t)) 0) = u := funext fun a => (h.at_zero a).deriv
  rw [field,he,ContinuousMap.mkD_of_continuous u.continuous]
  rfl

theorem unique (h : HasField f X u) (h' : HasField f X v) : u = v :=
  h.eq.symm.trans h'.eq

theorem add (h : HasField f X u) (k : HasField g X v) : HasField (f+g) X (u+v) :=
  fun a t => (h a t).add (k a t)

theorem sub (h : HasField f X u) (k : HasField g X v) : HasField (f-g) X (u-v) :=
  fun a t => (h a t).sub (k a t)

theorem mul (h : HasField f X u) (k : HasField g X v) : HasField (f*g) X (u*g+f*v) :=
  fun a t => (h a t).mul (k a t)

theorem smul (c : ℝ) (h : HasField f X u) : HasField (c • f) X (c • u) :=
  fun a t => (h a t).const_mul c

theorem const (X : Tangent n) (c : ℝ) :
    HasField (algebraMap ℝ (Space n) c) X 0 :=
  fun _ t => hasDerivAt_const t c

end HasField

def Change.pull (φ : Change n) : Space n →L[ℝ] Space n :=
  ContinuousMap.compCLM ℝ ℝ ⟨φ.F,φ.cont⟩

theorem Change.eval (φ : Change n) (f : Space n) (g) : φ.pull f g = f (φ.F g) := rfl

theorem Change.intertwine (φ : Change n) (hn : 0 < n) (he : Even n)
    {f u : Space n} {X : Tangent n} (h : HasField f (φ.orth.adj X) u) :
    HasField (φ.pull f) X (φ.pull u) := by
  intro g s
  simp only [Change.eval,φ.acts hn he]
  exact h (φ.F g) s
end
end HeatKernel.Spin
