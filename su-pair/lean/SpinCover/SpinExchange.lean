/-
Coordinate reflection exchanges the two points over minus the identity.
-/
import SpinCover.SpinMirror

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def oddAction (i : Fin n) (g : GroupEl n) := (odd_lift i g).choose

@[simp] theorem cover_odd (i : Fin n) (g : GroupEl n) :
    rep (cover (oddAction i g)) = M i * rep (cover g) * M i := (odd_lift i g).choose_spec.1

@[simp] theorem blade_odd (i : Fin n) (g : GroupEl n) :
    rep (blade (oddAction i g)) = L i * rep (blade g) * L i := (odd_lift i g).choose_spec.2

@[simp] theorem odd_one (i : Fin n) : oddAction i 1 = 1 :=
  blade_inj (rep_injective (by rw [blade_odd,map_one,rep_one,mul_one,L_square]))

theorem switch_sheet (i : Fin n) {z : GroupEl n} (hz : Deck z)
    {P : GroupEl n} (h : rep (cover P) = -1) : oddAction i P = z*P := by
  apply blade_inj
  apply rep_injective
  have hp := on_vectors P (e i)
  rw [h,neg_apply,one_apply_eq_self,map_neg,gamma_e,neg_mul] at hp
  rw [blade_odd,map_mul,rep_mul,hz.2,neg_one_mul,← neg_eq_iff_eq_neg.mpr hp,
    neg_mul,mul_assoc,L_square,mul_one]

def reflection (i : Fin n) : Change n where
  U := M i
  orth := reflect_orth i
  F := oddAction i
  linear := ContinuousLinearMap.mulLeftRight ℝ _ (M i,L i) (M i,L i)
  represents g := Prod.ext (cover_odd i g) (blade_odd i g)
  projects g h := by
    rw [cover_odd,cover_odd,map_mul,rep_mul,reflect_self,
      ← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ (M i) (M i),reflect_square,mul_one,
      mul_assoc (M i) _ (rep (cover h))]
end
end HeatKernel.Spin
