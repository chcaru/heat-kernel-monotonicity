/-
Evaluation at the source against all polynomial evolutions determines the kernel and its initial trace.
-/
import SpinCover.SpinDensity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def Tests (a : Frame n) (u : ℝ → Space n) :=
  ∀ m, ∀ v : ℝ → Space n, Flow a m v → ∀ t, 0 < t → pairing (u t) (v 0) = v t 1

theorem Samples.tests (A : Samples a) (hn : 2 ≤ n) (he : Even n) :
    Tests a (Stable.limit A.U) := by
  intro m v p t ht
  have h := tendsto_pair ((A.stable hn he).tendsto hn he ht) (tendsto_const_nhds (x:=v 0))
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    ((eventually_ge_atTop m).mono fun k hk => A.integrates p hk ht)

namespace Tests

theorem unique (p : Tests a u) (q : Tests a v) (ht : 0 < t) : u t = v t := by
  apply determine
  intro m f hf
  obtain ⟨y,hy,rfl⟩ := flow_exists a hf
  rw [p m y hy t ht,q m y hy t ht]

theorem mass (p : Tests a u) (ht : 0 < t) : pairing (u t) 1 = 1 := by
  have h := p 0 _ (Flow.constant a 0 1) t ht
  rw [map_one] at h
  exact h

theorem contract (p : Tests a u) (ht : 0 < t) (f : Space n) : |pairing (u t) f| ≤ ‖f‖ := by
  refine extend (P:=fun f => |pairing (u t) f| ≤ ‖f‖)
    (isClosed_le (productForm (u t)).continuous.abs continuous_norm) ?_ f
  intro m h hh
  obtain ⟨y,hy,rfl⟩ := flow_exists a hh
  rw [p m y hy t ht,abs_le]
  have b (g) : |y 0 g| ≤ ‖y 0‖ := (y 0).norm_coe_le_norm g
  have c := Flow.constant a m ‖y 0‖
  constructor
  · have he := (hy.add c).positive (fun g => neg_le_iff_add_nonneg.mp
      (abs_le.mp (b g)).1) ht.le 1
    exact neg_le_iff_add_nonneg.mpr he
  exact sub_nonneg.mp ((c.sub hy).positive (fun g => sub_nonneg.mpr (abs_le.mp (b g)).2) ht.le 1)

theorem starts (p : Tests a u) : Starts u (fun f => f 1) := by
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,⟨m,hm⟩,hh⟩ := (dense n).exists_dist_lt f (show 0 < ε/3 by positivity)
  obtain ⟨y,hy,rfl⟩ := flow_exists a hm
  have he := ((hy.time 0 1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp he (ε/3) (by positivity)] with t ht hd
  have h₁ := p.contract ht (f-y 0)
  rw [map_sub,p m y hy t ht] at h₁
  have h₂ : |f 1-y 0 1| ≤ ‖f-y 0‖ := (f-y 0).norm_coe_le_norm 1
  rw [dist_eq_norm] at hh
  rw [Real.dist_eq] at hd ⊢
  rw [abs_lt] at hd ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

end Tests
end
end HeatKernel.Spin
