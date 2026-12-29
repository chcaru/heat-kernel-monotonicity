/-
Coordinates for a local Gaussian test. The pole is at -q in the y chart, with the selected foot at y = 0.
-/
import PolarHeat.FaceTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]


structure Patch (V X : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace X] where
  E : Average X
  y : C(X,V)
  base : X
  zero : y base = 0
  q : V
  d : V
  perp : ⟪q,d⟫ = 0
  dim : ℝ
  dim_nonneg : 0 ≤ dim
  normalization : ℝ → ℝ
  positive : ∀ u, 0 < u → 0 < normalization u
  Y : ℝ → C(X,ℝ)
  grad : ℝ → C(X,V)
  cutoff : ∀ r,0 < r → ∀ x, 0 ≤ Y r x
  at_zero : ∀ r,0 < r → 0 < Y r base
  B : C(X,ℝ)

namespace Patch

variable (P : Patch V X)

def coords : Coordinates X where
  yy := ⟨fun x => ‖P.y x‖^2, by fun_prop⟩
  yq := ⟨fun x => ⟪P.y x,P.q⟫, by fun_prop⟩
  qq := ‖P.q‖^2
  yd := ⟨fun x => ⟪P.y x,P.d⟫, by fun_prop⟩
  B := P.B

def gaussian (u : ℝ) : C(X,ℝ) :=
  ⟨fun x => P.normalization u * Real.exp (-‖P.y x‖^2/(4*u)), by fun_prop⟩

def slice (t u : ℝ) : Slice X where
  mass := P.gaussian u * P.Y (t-u)
  radial := P.gaussian u * ⟨fun x => ⟪P.y x,P.grad (t-u) x⟫, by fun_prop⟩
  pole := P.gaussian u * ⟨fun x => ⟪P.q,P.grad (t-u) x⟫, by fun_prop⟩
  tangent := P.gaussian u * ⟨fun x => ⟪P.d,P.grad (t-u) x⟫, by fun_prop⟩

def I (t u : ℝ) : ℝ :=
  if u = 0 then P.Y t P.base else P.E.val (P.slice t u).mass

def J (t u : ℝ) : ℝ :=
  if u = 0 then ⟪P.d,P.grad t P.base⟫ else
    P.E.val (P.slice t u).tangent + P.E.val (P.coords.adjust (P.slice t u))

lemma shift (ε : ℝ) (x : X) : P.coords.shift ε x = ‖P.y x + ε • P.q‖^2 := by
  simp only [Coordinates.shift,coords,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.coe_mk,smul_eq_mul,ContinuousMap.one_apply,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma positive_gaussian {u : ℝ} (hu : 0 < u) (x) : 0 < P.gaussian u x :=
  mul_pos (P.positive _ hu) (exp_pos _)

lemma mass (t u : ℝ) (x) :
    (P.slice t u).mass x = P.gaussian u x * P.Y (t-u) x := rfl

lemma zero_I (t) : P.I t 0 = P.Y t P.base := if_pos rfl

lemma zero_J (t) : P.J t 0 = ⟪P.d,P.grad t P.base⟫ := if_pos rfl

end Patch
end
end PolarHeat.Face
