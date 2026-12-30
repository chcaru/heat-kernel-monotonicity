/-
Orthonormal coordinates and arbitrary positive side lengths for the ordered chamber.
-/
import PolarHeat.AngularSigns

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

/-- A choice of orthonormal coordinates and positive intercepts. -/
structure Coordinates (k : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  axis : Fin (k+1) → V
  basis : Orthonormal ℝ axis
  spans : space axis = ⊤
  length : Fin (k+1) → ℝ
  pos : ∀ i, 0 < length i

namespace Coordinates
variable (c : Coordinates k V)

def ratio (x : V) (i : Fin (k+1)) := ⟪c.axis i,x⟫ / c.length i

def simplex (x : V) :=
  c.ratio x 0 ≤ 1 ∧ 0 ≤ c.ratio x (Fin.last k) ∧
  ∀ i : Fin k, c.ratio x i.succ ≤ c.ratio x i.castSucc

def inside (x : V) :=
  c.ratio x 0 < 1 ∧ 0 < c.ratio x (Fin.last k) ∧
  ∀ i : Fin k, c.ratio x i.succ < c.ratio x i.castSucc

def side (i : Fin (k+1)) := (2 * c.length 0 ^ 2) / c.length i

def axes (i : Fin (k+1)) := c.side i • c.axis i

theorem side_pos (i) : 0 < c.side i :=
  div_pos (mul_pos two_pos (pow_pos (c.pos 0) _)) (c.pos i)

lemma norm (i) : ‖c.axes i‖ = c.side i := by
  rw [axes,norm_smul,Real.norm_of_nonneg (c.side_pos i).le,c.basis.norm_eq_one,mul_one]

lemma normalized (i) : direction c.axes i = c.axis i := by
  rw [direction,c.norm,axes,inv_smul_smul₀ (c.side_pos _).ne']

theorem frame : Frame c.axes := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [c.norm]
    exact pow_pos (c.side_pos _) _
  rw [axes,axes,real_inner_smul_left,real_inner_smul_right,c.basis.inner_eq_zero hij,
    mul_zero,mul_zero]

theorem span : space c.axes = ⊤ := by
  apply top_unique
  rw [← c.spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← c.normalized i]
  exact (space c.axes).smul_mem _ (space_mem c.axes i)

lemma scaled (x : V) (i) :
    ⟪c.axes i,x⟫ = (2 * c.length 0 ^ 2) * c.ratio x i := by
  rw [axes,real_inner_smul_left,side,ratio]
  ring

lemma cutoff : ‖c.axes 0‖ ^ 2 = 2 * (2 * c.length 0 ^ 2) := by
  have hp := c.pos 0
  rw [c.norm,side]
  field_simp

end Coordinates
end Ordered

end
end PolarHeat.Harmonic
