/-
The two-plane rotation interchanges short and long D₄ orbits.
-/
import PolarHeat.EvenGrid

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


lemma block_quad (h : Quad r u v w z) : Quad (2*r) (u+v) (u-v) (w+z) (w-z) := by
  refine ⟨mul_pos two_pos h.pos,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_comm u v,real_inner_comm w z,
      real_inner_self_eq_norm_sq,h.hu,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz] <;> ring

lemma switch_rows (g : V → ℝ) (A B C D : V) :
    long ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (A-B)) ((1/2:ℝ) • (C+D))
      ((1/2:ℝ) • (C-D)) g = short A B C D g := by
  unfold long short pair
  rw [show (2:ℝ) • ((1/2:ℝ) • (A+B)) = A+B by module]
  rw [show (2:ℝ) • ((1/2:ℝ) • (A-B)) = A-B by module]
  rw [show (2:ℝ) • ((1/2:ℝ) • (C+D)) = C+D by module]
  rw [show (2:ℝ) • ((1/2:ℝ) • (C-D)) = C-D by module]
  rw [show (1/2:ℝ) • (A+B) - ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C+D)+(1/2:ℝ) • (C-D)) =
    B-C by module]
  rw [show (1/2:ℝ) • (A+B) + ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C+D)+(1/2:ℝ) • (C-D)) =
    A+C by module]
  rw [show (1/2:ℝ) • (A+B) - ((1/2:ℝ) • (C+D)+(1/2:ℝ) • (C-D)-(1/2:ℝ) • (A-B)) =
    A-C by module]
  rw [show (1/2:ℝ) • (A+B) + ((1/2:ℝ) • (C+D)+(1/2:ℝ) • (C-D)-(1/2:ℝ) • (A-B)) =
    B+C by module]
  rw [show (1/2:ℝ) • (A+B) - ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C-D)-(1/2:ℝ) • (C+D)) =
    B+D by module]
  rw [show (1/2:ℝ) • (A+B) + ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C-D)-(1/2:ℝ) • (C+D)) =
    A-D by module]
  rw [show (1/2:ℝ) • (A+B) - ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C+D)-(1/2:ℝ) • (C-D)) =
    B-D by module]
  rw [show (1/2:ℝ) • (A+B) + ((1/2:ℝ) • (A-B)+(1/2:ℝ) • (C+D)-(1/2:ℝ) • (C-D)) =
    A+D by module]
  ring

lemma scaled_plus (r : ℝ) (x y : V) :
    rescale (2*r) (x+y) = (1/2:ℝ) • (rescale r x + rescale r y) := by
  simp only [rescale]
  module

lemma scaled_minus (r : ℝ) (x y : V) :
    rescale (2*r) (x-y) = (1/2:ℝ) • (rescale r x - rescale r y) := by
  simp only [rescale]
  module
end
end PolarHeat.ClassicalType
