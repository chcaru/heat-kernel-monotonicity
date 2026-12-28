/-
Polynomial approximations are Cauchy in energy, as are all invariant derivatives.
-/
import SpinCover.SpinSampling

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

abbrev Sequence (n : ℕ) := ℕ → ℝ → Space n

structure Stable (a : Frame n) (W : Sequence n) : Prop where
  flow : ∀ m, Flow a m (W m)
  tail : ∀ t, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ m, energy (W k t - W m t) < ε

theorem Samples.stable (A : Samples a) (hn : 2 ≤ n) (he : Even n) : Stable a A.U := by
  refine ⟨A.flow,?_⟩
  intro t ht ε hε
  let S := Set.range (fun k => energy (A.U k t))
  have hb : BddAbove S := ⟨major hn t,by rintro _ ⟨k,rfl⟩; exact A.bound hn he k ht⟩
  obtain ⟨_,⟨N,rfl⟩,hN⟩ := exists_lt_of_lt_csSup (s:=S) (Set.range_nonempty _)
    (sub_lt_self (sSup S) hε)
  refine ⟨N,fun m hm k hk => ?_⟩
  have h := energy_nonneg (A.U m t-A.U N t)
  rw [A.orthogonal hm ht] at h
  rw [A.orthogonal hk ht]
  linarith [show energy (A.U k t) ≤ sSup S from le_csSup hb (Set.mem_range_self k)]

variable {W : Sequence n}

namespace Stable

theorem difference (p : Stable a W) (hm : m ≤ k) : Flow a k (fun y => W k y - W m y) :=
  (p.flow k).sub ((p.flow m).raise hm)

theorem diff (p : Stable a W) (hn : 0 < n) (he : Even n) (X : Tangent n) :
    Stable a (fun m t => field X (W m t)) := by
  refine ⟨fun m => (p.flow m).field_flow hn he X,?_⟩
  intro t ht ε hε
  let c := a.coeffSq X / (2*(t-t/2))
  have hc : 0 ≤ c := div_nonneg (a.coeff_nonneg X)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (half_le_self ht.le)))
  obtain ⟨N,hN⟩ := p.tail (t/2) (half_pos ht) (ε/(c+1)) (by positivity)
  refine ⟨N,fun m hm k hk => ?_⟩
  have h := (p.difference hk).field_energy hn he X (half_lt_self ht)
  rw [((tower_field ((p.flow k).mem t) X).sub (tower_field ((p.flow m).mem t) X)).eq] at h
  refine lt_of_le_of_lt h ?_
  have hd := (lt_div_iff₀ (show 0 < c+1 by positivity)).mp (hN m hm k hk)
  change c * energy _ < ε
  linarith [energy_nonneg (W k (t/2)-W m (t/2))]

def limit (W : Sequence n) (t : ℝ) : Space n := limUnder atTop (fun i => W i t)

theorem uniform_tail (p : Stable a W) (hn : 2 ≤ n) (he : Even n) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ m, ∀ t ≥ s, dist (W k t) (W m t) < ε := by
  let c := major hn (s/2)
  have hc : 0 ≤ c := major_nn _ _
  obtain ⟨N,hN⟩ := p.tail _ (half_pos hs) (ε^2/(c+1)) (by positivity)
  refine ⟨N,fun m hm k hk t ht => ?_⟩
  have h := (p.difference hk).after hn he (half_pos hs) (show 2*(s/2) ≤ t from by linarith)
  have hd := (lt_div_iff₀ (show 0 < c+1 by positivity)).mp (hN m hm k hk)
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt h ?_
  change c * energy _ < ε ^ 2
  linarith [energy_nonneg (W k (s/2)-W m (s/2))]

end Stable
end
end HeatKernel.Spin
