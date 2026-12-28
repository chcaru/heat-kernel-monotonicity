/-
The two lifted gradients vanish and the Hessians coincide by the summed reflection identity.
-/
import SpinCover.SpinAverage

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

namespace Fundamental

theorem reflect_field (p : Fundamental a u) (hn : 0 < n) (he : Even n) (ht : 0 < t)
    (i : Fin n) (X : Tangent n) :
    field X (u t) = (reflection i).pull (field (flipVel i X) (u t)) := by
  have h := (reflection i).intertwine hn he (X:=X) (p.regular t ht _).1
  rw [p.reflected hn he i ht] at h
  exact h.eq

theorem reflect_mixed (p : Fundamental a u) (hn : 0 < n) (he : Even n) (ht : 0 < t)
    (i : Fin n) (X Y : Tangent n) :
    field X (field Y (u t)) =
      (reflection i).pull (field (flipVel i X) (field (flipVel i Y) (u t))) := by
  rw [p.reflect_field hn he ht i Y]
  exact ((reflection i).intertwine hn he ((p.regular t ht (flipVel i Y)).2 _)).eq

theorem first_balance (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n)
    (hz : Deck z) (ht : 0 < t) (hg : rep (cover g) = -1) (X : Tangent n) :
    (n:ℝ) * field X (u t) g = ((n:ℝ)-4) * field X (u t) (z*g) := by
  obtain ⟨J⟩ := p.jet hn he ht
  have h (i : Fin n) : J.first X g = J.first (flipVel i X) (z*g) := by
    rw [J.one,J.one,p.reflect_field (by omega) he ht i X,Change.eval,
      show (reflection i).F g = z*g from switch_sheet i hz hg]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,← ContinuousMap.sum_apply,← map_sum,sum_flip,map_smul,
    ContinuousMap.smul_apply,smul_eq_mul,J.one,nsmul_eq_mul] at hh
  exact hh

theorem critical (p : Fundamental a u) (hn : 6 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) (X : Tangent n) : field X (u t) g = 0 := by
  obtain ⟨z,hz⟩ := has_deck (show 0 < n by omega)
  have hh := p.first_balance (by omega) he hz ht hg X
  have h := p.first_balance (by omega) he hz ht
    (show rep (cover (z*g)) = -1 by rw [map_mul,hz.1,one_mul,hg]) X
  rw [← mul_assoc,hz.square,one_mul] at h
  have hc : (6:ℝ) ≤ n := by exact_mod_cast hn
  have heq : field X (u t) (z*g) = -field X (u t) g := by linarith
  rw [heq] at hh
  apply (mul_eq_zero.mp (show (2*(n:ℝ)-4) * field X (u t) g = 0 by linarith)).resolve_left
  linarith

theorem equal_mixed (p : Fundamental a u) (hn : 6 ≤ n) (he : Even n) (hz : Deck z)
    (ht : 0 < t) (hg : rep (cover g) = -1) (X Y : Tangent n) :
    field X (field Y (u t)) g = field X (field Y (u t)) (z*g) := by
  obtain ⟨J⟩ := p.jet (by omega) he ht
  have h (i : Fin n) :
      J.second.flip Y (flipVel i X) g = J.second X (flipVel i Y) (z*g) := by
    rw [LinearMap.flip_apply,J.two,J.two,p.reflect_mixed (by omega) he ht i (flipVel i X) Y,
      flip_twice,Change.eval,show (reflection i).F g = z*g from switch_sheet i hz hg]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  simp only [← ContinuousMap.sum_apply,← map_sum,sum_flip,map_smul,ContinuousMap.smul_apply,
    smul_eq_mul] at hh
  simp only [LinearMap.flip_apply,J.two] at hh
  have hc : (6:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_left_cancel₀ (by linarith : (n:ℝ)-4 ≠ 0) hh

end Fundamental
end
end HeatKernel.Spin
