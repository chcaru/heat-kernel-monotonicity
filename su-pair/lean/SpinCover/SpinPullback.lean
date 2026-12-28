/-
Pulling back a downstairs solution commutes with the heat operator for the lifted metric.
-/
import SpinCover.SpinDirectional

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def pullBase (F : Base n → ℝ) : Space n := ContinuousMap.mkD (fun g => F (cover g)) 0

theorem pull_eval {F : Base n → ℝ} (h : Continuous F) (g : GroupEl n) :
    pullBase F g = F (cover g) := by
  rw [pullBase,ContinuousMap.mkD_of_continuous (show Continuous (fun g : GroupEl n => F (cover g)) from h.comp cover_cont)]
  rfl

theorem pull_first {F : Base n → ℝ} (h : Regular 1 F) (X : Tangent n) :
    HasField (pullBase F) X (pullBase (along X.property F)) := by
  intro g s
  simp only [pull_eval h.cont,pull_eval ((Regular.step (k:=0) h X.property).cont),
    map_mul,cover_move]
  exact h.deriv X.property (cover g) s

theorem pull_twice {F : Base n → ℝ} (h : Regular 2 F) : Twice (pullBase F) := by
  intro X
  have hh := pull_first (h.lower (show (1 : ℕ∞ω) ≤ 2 from by norm_num)) X
  rw [hh.eq]
  refine ⟨hh,fun Y => ?_⟩
  have hy := pull_first (Regular.step (k:=1) h X.property) Y
  rw [hy.eq]
  exact hy

theorem pull_lap {F : Base n → ℝ} (h : Regular 2 F) (a : Frame n) (x : GroupEl n) :
    a.lap (pullBase F) x = a.identity.laplacian F (cover x) := by
  rw [Frame.lap,ContinuousMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have h₁ := pull_first (h.lower (show (1 : ℕ∞ω) ≤ 2 from by norm_num)) (a.V i)
  have h₂ := Regular.step (k:=1) h (a.V i).property
  rw [h₁.eq,(pull_first h₂ (a.V i)).eq,pull_eval (Regular.step (k:=0) h₂ (a.V i).property).cont]

variable {K : ℝ → Base n → ℝ} {P : Base n}

theorem pull_solution (p : Polar.Kernel a.identity P K) :
    Solution a (fun t => pullBase (K t)) := by
  let A (q : ℝ × GroupEl n) := (q.1,cover q.2)
  have hc : Continuous A := continuous_fst.prodMk (cover_cont.comp continuous_snd)
  refine ⟨fun t ht => pull_twice (p.regular t ht),?_,?_,?_⟩
  · intro t ht g
    apply ((p.joint t ht (cover g)).comp (x:=(t,g)) hc.continuousAt).congr
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with q hq
    exact (pull_eval (p.regular q.1 hq).cont q.2).symm
  · intro t ht g
    apply ((p.operator t ht (cover g)).comp (x:=(t,g)) hc.continuousAt).congr
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with q hq
    exact (pull_lap (p.regular q.1 hq) a q.2).symm
  intro t ht g
  rw [pull_lap (p.regular t ht)]
  apply (p.equation t ht (cover g)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  exact pull_eval (p.regular y hy).cont g
end
end HeatKernel.Spin
