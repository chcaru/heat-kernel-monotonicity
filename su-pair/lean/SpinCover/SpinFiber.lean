/-
Averaging a spin heat density over a fiber gives exactly the orthogonal heat density.
-/
import SpinCover.SpinSymmetry

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def shift (z : GroupEl n) : Space n →L[ℝ] Space n := (Change.left z).pull

theorem shift_eval (z : GroupEl n) (f : Space n) (g : GroupEl n) : shift z f g = f (z*g) := rfl

theorem shift_dual (hz : Deck z) (f h : Space n) : pairing (shift z f) h = pairing f (shift z h) := by
  have hh := integral_mul_left_eq_self (μ:=haar n) (fun g => f g * h (z*g)) z
  simp only [← mul_assoc,hz.square,one_mul] at hh
  exact hh

namespace Fundamental

theorem fiber (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (hz : Deck z) (ht : 0 < t) :
    u t + shift z (u t) = (2:ℝ) • downstairs hn 1 t := by
  apply determine
  intro m f hf
  obtain ⟨v,q,rfl⟩ := flow_exists a hf
  rw [map_add pairing,LinearMap.add_apply,shift_dual hz,p.tests _ _ q _ ht,
    map_smul pairing,LinearMap.smul_apply,smul_eq_mul,← q.averaged hn he hz ht 1]
  have h := p.tests _ _ (q.change (by omega) he (Change.left z)) t ht
  rw [show pairing (u t) (shift z (v 0)) = v t (z*1) from h,avg]
  ring

theorem fiber_eval (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (hz : Deck z)
    (ht : 0 < t) (g : GroupEl n) :
    u t g + u t (z*g) = 2 * (SO hn).heat t 1 (cover g) := by
  have h := DFunLike.congr_fun (p.fiber hn he hz ht) g
  rw [ContinuousMap.add_apply,shift_eval,ContinuousMap.smul_apply,smul_eq_mul,down_eval _ ht,
    map_one] at h
  exact h

theorem antipodal (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) : u t g = (SO hn).heat t 1 (cover g) := by
  have hn' : 0 < n := by omega
  obtain ⟨z,hz⟩ := has_deck hn'
  let i : Fin n := ⟨0,hn'⟩
  have hh : u t (oddAction i g) = u t g := DFunLike.congr_fun (p.reflected hn' he i ht) g
  rw [switch_sheet i hz hg] at hh
  linarith [p.fiber_eval hn he hz ht g]

theorem increasing (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (ht : 0 < t)
    (hg : rep (cover g) = -1) : 0 < deriv (fun s => u s g) t := by
  have h : (fun s => u s g) =ᶠ[𝓝 t] (fun s => (SO hn).heat s 1 (cover g)) :=
    (lt_mem_nhds ht : ∀ᶠ r in 𝓝 t, 0 < r).mono fun _ hr => p.antipodal hn he hr hg
  rw [h.deriv_eq]
  exact (SO hn).bottom_deriv hg ht

end Fundamental
end
end HeatKernel.Spin
