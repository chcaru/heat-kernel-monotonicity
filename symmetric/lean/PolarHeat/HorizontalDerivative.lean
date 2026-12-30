/-
Evaluate a scalar's iterated covariant derivatives by moving the trailing directions parallel to first order.
-/
import PolarHeat.SymbolsSmooth

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable {n : ℕ}

/-- A base point with an ordered list of tangent directions in local coordinates. -/
abbrev Args (E : Type) (n : ℕ) := E × (Fin n → E)

def tail (q : Args E (n+1)) : Args E n := (q.1,Fin.tail q.2)

def horizontal (g : E → Form E) (q : Args E (n+1)) : Args E n :=
  (q.2 0,fun i => -symbols g q.1 (q.2 0) (q.2 i.succ))

/-- The next derivative differentiates the scalar evaluation on the bundle of
ordered tangent tuples along the horizontal lift of the first argument.
All orders are unsymmetrized. -/
def covariant (g : E → Form E) (u : E → ℝ) : (n : ℕ) → Args E n → ℝ
  | 0 => u ∘ Prod.fst
  | n+1 => fun q => fderiv ℝ (covariant g u n) (tail q) (horizontal g q)

def push (ϕ : E → F) (q : Args E n) : Args F n :=
  (ϕ q.1,fun i => fderiv ℝ ϕ q.1 (q.2 i))

theorem tail_push (q : Args E (n+1)) : tail (push ϕ q) = push ϕ (tail q) := rfl

theorem smooth_tail (q : Args E (n+1)) : ContDiffAt ℝ ∞ tail q := by
  refine contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact (contDiffAt_apply _ _ i.succ _).comp q contDiffAt_snd

theorem smooth_horizontal [FiniteDimensional ℝ E] (q : Args E (n+1))
    (hg : ContDiffAt ℝ ∞ g q.1) (hp : Positive (g q.1)) :
    ContDiffAt ℝ ∞ (horizontal g) q := by
  have hd (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun z : Args E (n+1) => z.2 i) q :=
    (contDiffAt_apply _ _ i _).comp q contDiffAt_snd
  refine (hd 0).prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact (smooth_symbols hg hp contDiffAt_fst (hd 0) (hd i.succ)).neg

end Tensor
end
end PolarHeat.Geometry
