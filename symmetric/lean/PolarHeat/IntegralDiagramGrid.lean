/-
Exact finite coordinate checks for two-length root systems in an orthogonal frame.
-/
import PolarHeat.ClassifyDiagram
import PolarHeat.CartanBasis

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

/-- Entries of the diagonal metric in units of ρ. -/
structure Basis (ρ : ℝ) (w : Row n) (u : Fin n → V) : Prop where
  pos : 0 < ρ
  size : ∀ i, ‖u i‖^2 = ρ * w i
  ortho : ∀ i j, i ≠ j → ⟪u i,u j⟫ = 0
  nz : ∀ i, u i ≠ 0

def dot (w α β : Row n) : ℤ := (List.ofFn fun i => w i * α i * β i).sum

theorem Basis.coord (g : Basis ρ w u) (α : Row n) (i) :
    ⟪u i,combine u α⟫ = ρ * w i * α i := by
  rw [combine,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,g.size,mul_comm]
  · intro j _ hne
    rw [real_inner_smul_right,g.ortho _ _ hne.symm,mul_zero]
  simp

theorem Basis.product (g : Basis ρ w u) (α β : Row n) :
    ⟪combine u α,combine u β⟫ = ρ * dot w α β := by
  rw [combine,sum_inner,dot,List.sum_ofFn,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left,g.coord]
  push_cast
  ring

theorem Basis.injective (g : Basis ρ w u) : Function.Injective (combine u) := by
  intro a b he
  funext i
  have e := congrArg (fun x : V => ⟪u i,x⟫) he
  simp only [g.coord] at e
  have ht : ρ * w i ≠ 0 := (g.size i) ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr (g.nz i))
  exact_mod_cast mul_left_cancel₀ ht e

def coeff (w α β : Row n) := (2 * dot w α β) / dot w α α

def act (w α β : Row n) : Row n := fun i => β i - coeff w α β * α i

def exactStep (w α β : Row n) := coeff w α β * dot w α α = 2 * dot w α β

theorem Basis.height_is (g : Basis ρ w u) (ha : combine u α ≠ 0) (he : exactStep w α β) :
    height (combine u α) (combine u β) = coeff w α β := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [height_eq,div_eq_iff hn,← real_inner_self_eq_norm_sq,real_inner_comm (combine u α) (combine u β),
    g.product,g.product]
  have hk := congrArg (Int.cast (R := ℝ)) (show coeff w α β * dot w α α = 2 * dot w α β from he)
  push_cast at hk
  linear_combination -ρ * hk

theorem Basis.step (g : Basis ρ w u) (ha : combine u α ≠ 0) (he : exactStep w α β) :
    reflect (combine u α) (combine u β) = combine u (act w α β) := by
  rw [reflect_eq,g.height_is ha he]
  simp only [combine,act,Int.cast_sub,Int.cast_mul,sub_smul,mul_smul,sum_sub_distrib,smul_sum]

end Grid

end
end PolarHeat.Dynkin
