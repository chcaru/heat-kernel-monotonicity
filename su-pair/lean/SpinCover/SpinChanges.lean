/-
An ambient linear symmetry lifting an isometry intertwines the invariant vector fields.
-/
import SpinCover.SpinAdjoint

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

structure Change (n : ℕ) where
  U : Op (Plane n)
  orth : Orthogonal (realForm n) U
  F : GroupEl n → GroupEl n
  linear : PairOp n →L[ℝ] PairOp n
  represents : ∀ g, embed (F g) = linear (embed g)
  projects : ∀ g h, rep (cover (F (g*h))) = rep (cover (F g)) * (U * rep (cover h) * star U)

namespace Change

variable (φ : Change n)

@[fun_prop] theorem cont : Continuous φ.F :=
  embedding.isInducing.continuous_iff.mpr (by
    simp only [Function.comp_def,φ.represents]
    exact φ.linear.continuous.comp embed_cont)

theorem acts (hn : 0 < n) (he : Even n) (g : GroupEl n) (X : Tangent n) (s : ℝ) :
    φ.F (g * move X s) = φ.F g * move (φ.orth.adj X) s := by
  have h₁ : Continuous (fun t => φ.F (g * move X t)) := φ.cont.comp (continuous_const.mul (move_cont X))
  have h₂ : Continuous (fun s => φ.F g * move (φ.orth.adj X) s) := continuous_const.mul (move_cont _)
  refine congrFun ((covering hn he).eq_of_comp_eq h₁ h₂ ?_ 0 ?_) s
  · ext1 t
    apply rep_injective
    simp only [Function.comp_def,φ.projects,map_mul,rep_mul,cover_move,φ.orth.project]
  simp

def left (g : GroupEl n) : Change n where
  U := 1
  orth := Orthogonal.of_group (1 : Base n)
  F h := g*h
  linear := ContinuousLinearMap.mul ℝ _ (embed g)
  represents h := map_mul embed g h
  projects h k := by simp [mul_assoc]

def right (g : GroupEl n) : Change n where
  U := star (rep (cover g))
  orth := (Orthogonal.of_group (cover g)).inv
  F h := h*g
  linear := (ContinuousLinearMap.mul ℝ _).flip (embed g)
  represents h := map_mul embed h g
  projects h k := by
    simp only [map_mul,rep_mul,star_star]
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (rep (cover g)) (star _),rep_right,mul_one,mul_assoc]

end Change
end
end HeatKernel.Spin
