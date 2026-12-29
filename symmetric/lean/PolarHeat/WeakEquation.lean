/-
Local weighted heat equation with arbitrary smooth test functions. All traces are ordinary Euclidean directional derivatives.
-/
import PolarHeat.ConeGaussian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}


namespace Patch

variable [FiniteDimensional ℝ V] {P : Patch V X}

def restrictTo (P : Patch V X) (f : V → ℝ) (hf : Continuous f) : C(X,ℝ) :=
  ⟨fun x => f (P.y x), hf.comp P.y.continuous⟩

/-- The third entry is a continuous representative of the model
Laplacian. Its formula need only hold off the incident hyperplanes. -/
def Test (P : Patch V X) (S : ι → Factor V) (φ U R : C(X,ℝ)) : Prop :=
  ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, φ x = f (P.y x)) ∧
    (∀ x, U x = D (P.y x) f (P.y x)) ∧
    ∀ x, FreePoint S (P.y x) → R x = coneOp S f (P.y x)

structure Equation (P : Patch V X) (S : ι → Factor V)
    (A : C(X,ℝ)) (R : ℝ → C(X,ℝ)) [CompactSpace X] : Prop where
  scaling : P.rescaling
  dimension : P.dim = exponent S
  tangent : ∀ i, ⟪(S i).a,P.d⟫ = 0
  weak : ∀ r, 0 < r → ∃ T : C(X,ℝ), HasDerivAt P.Y T r ∧
    ∀ (f : V → ℝ), ContDiff ℝ ∞ f → ∀ (φ U : C(X,ℝ)), (∀ x,φ x = f (P.y x)) →
      (∀ x,FreePoint S (P.y x) → U x = coneOp S f (P.y x)) →
      P.E.val (φ*T) = P.E.val ((U + φ*A) * P.Y r + φ * R r)

/-- A solution of the elementary radial transport equation.
The Laplacian of B is allowed to be any continuous representative. -/
def Transport (P : Patch V X) (S : ι → Factor V) (A : C(X,ℝ)) :=
  ∃ B' : C(X,ℝ), P.Test S P.B (A-P.B) B'

lemma constant_test (P : Patch V X) (S : ι → Factor V) : P.Test S 1 0 0 := by
  refine ⟨fun _ => 1,contDiff_const,fun _ => rfl,?_,?_⟩
  · intro x; simp [D]
  intro x _
  have hh (e : V) : D e (fun _ => 1) = fun _ => 0 := by funext z;simp [D]
  simp only [coneOp,hh]
  simp [D]

lemma coordinate_test (hn : ∀ i, ⟪(S i).a,P.d⟫ = 0) :
    P.Test S P.coords.yd P.coords.yd 0 := by
  exact ⟨linear P.d,smooth_linear _,fun _ => rfl,fun x => (linear_D ..).symm,
    fun _ _ => (linear_op hn _).symm⟩

lemma coordinate_product {φ U R : C(X,ℝ)} (h : P.Test S φ U R)
    (hn : ∀ i, ⟪(S i).a,P.d⟫ = 0) :
    ∃ B : C(X,ℝ), P.Test S (P.coords.yd*φ) (P.coords.yd*(φ+U)) B := by
  obtain ⟨f,hf,he,hu,hr⟩ := h
  let W := P.restrictTo (D P.d f) (smoothD hf _).continuous
  refine ⟨P.coords.yd*R + (2:ℝ) • W,linear P.d * f,(smooth_linear _).mul hf,?_,?_,?_⟩
  · intro x; rw [ContinuousMap.mul_apply,he];rfl
  · intro x
    rw [product_D (smooth_linear _) hf,linear_D,ContinuousMap.mul_apply,
      ContinuousMap.add_apply,he,hu]
    simp only [coords,linear,ContinuousMap.coe_mk,mul_add]
  intro x hx
  have hd (v) : D v (linear P.d) (P.y x) = 1 * ⟪v,P.d⟫ := by rw [one_mul,linear_D]
  rw [cone_product S _ (smooth_linear _) hf hd,linear_op hn,
    ContinuousMap.add_apply,ContinuousMap.mul_apply,hr _ hx,ContinuousMap.smul_apply,
    smul_eq_mul,zero_mul,zero_add,mul_one]
  rfl

end Patch
end
end PolarHeat.Face
