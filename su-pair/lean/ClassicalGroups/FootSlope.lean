/-
The all-time sign at the perpendicular foot, in either edge coordinate.
-/
import ClassicalGroups.SegmentDerivative

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

open Turns Transitions Branches
open scoped Matrix.Norms.L2Operator

variable {i : Fin (m+1)} {t s : ℝ}
def edgeF (m : ℕ) (T u : ℝ) := K m T ((m+1:ℕ)*u-1)

theorem positive_on (hm : 0 < m) (hT : 0 < T) (hd : D ∈ Set.Ioo (0:ℝ) 1) :
    0 < K m T D := by
  rw [K,actual_edge]
  exact Central.density_edge_pos hm _ (by positivity) hd

theorem log_slope (m : ℕ) (hT : 0 < T) (hd : 0 < K m T D) :
    Central.slope m 1 D (π^2/T) = deriv (K m T) D / K m T D := by
  have he : K m T = fun x => Weyl.density (π^2/T) (Central.edge m 1 x) :=
    funext fun x => by rw [K,actual_edge]
  rw [← deriv.log (base_deriv (0:Fin (m+1)) hT D).differentiableAt hd.ne',he]
  rfl

theorem derivative_negative (hm : 3 ≤ m) (hT : 0 < T) :
    deriv (K m T) (1/m) < 0 := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1:ℝ)/m ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hp := positive_on (by omega : 0 < m) hT hd
  have H := (Central.projection (by decide : 0 < 1) (by omega : 1 < m)
    (by positivity : 0 < π^2/T)).2.1
  rw [Nat.cast_one,Nat.cast_one,log_slope m hT hp,
    sign_eq_neg_one_iff.mpr (show (2:ℝ)*1-m < 0 by linarith),
    sign_eq_neg_one_iff,div_lt_iff₀ hp,zero_mul] at H
  exact H

theorem F_deriv (hm : 0 < m) (hT : 0 < T) :
    deriv (edgeF m T) (1/m) = (m+1:ℕ)*deriv (K m T) (1/m) := by
  have H := ((hasDerivAt_id' ((1:ℝ)/m)).const_mul ((m+1:ℕ):ℝ)).sub_const 1
  have e : ((m+1:ℕ):ℝ)*(1/m)-1 = 1/m := by push_cast;field_simp;ring
  have hd := base_deriv (0:Fin (m+1)) hT (((m+1:ℕ):ℝ)*(1/m)-1)
  have hh := hd.comp (h := fun u => ((m+1:ℕ):ℝ)*u-1) _ H
  rw [← hd.deriv,e,mul_one,mul_comm (deriv _ _)] at hh
  exact hh.deriv

theorem perpendicular_foot (hm : 3 ≤ m) (ht : 0 < t) :
    deriv (edgeF m (π^2/t)) (1/m) < 0 := by
  rw [F_deriv (by omega) (by positivity)]
  exact mul_neg_of_pos_of_neg (by positivity) (derivative_negative hm (by positivity))
end
end HeatKernel.FirstFoot.Layer
