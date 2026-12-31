/-
The differentiated polar equation in the orthonormal frame, with the actual log-density Hessian.
-/
import PolarHeat.EnergyDomain
import PolarHeat.PropagationLimit

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

def hessLog (R : κ → Factor V) (n : κ → ℕ) (x v y : V) :=
  second (log ∘ jac R n) x v y

theorem flow_component (hn : Natural R n) (h : Flow (panels c.axes) R U)
    (ht : 0 < t) (hx : x ∈ cell c) (v : V) :
    D clock (D (spatial v) U) (t,x) =
      radialOp R (D v (slice U t)) x + hessLog R n x v (gradV (slice U t) x) := by
  have hi := (c.inside_iff x).mp hx
  have hr : PDE.Free R x := fun i => h.regular i x hi
  have hv : PDE.Tangent (panels c.axes) x v := fun w hw he => False.elim ((hi w hw).ne' he)
  have he : slice (D (spatial v) U) t = D v (slice U t) :=
    funext fun y => slice_grad h.smooth t y v
  have eq := h.tangential (finite_walls c) hi (z := (t,x)) ht (cell_sub c hx) hv
  rw [slice_generator (smoothD h.smooth _) _ hr,he,← grad_matrix,grad_apply,
    slice_grad h.smooth] at eq
  rw [eq,hessLog,log_matrix hn hr,real_inner_comm,gradV_inner]
  rfl

end
end PolarHeat.Chamber
