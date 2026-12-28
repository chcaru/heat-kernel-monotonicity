/-
One representative per sign orbit, with an increasing amplitude coordinate.
-/
import ClassicalGroups.LocalCoordinate

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def target (a : Bool) (s : ℝ) := if a then √(-s) else s
def active (a : Bool) (s : ℝ) : Prop := s < 0 ∨ (a = false ∧ 0 < s)
def oriented (a : Bool) (r : ℝ) : Prop := r ≠ 0 ∧ (a = true → 0 < r)

theorem target_cont (a : Bool) : Tendsto (target a) (𝓝 0) (𝓝 0) := by
  cases a
  · exact tendsto_id
  simpa [target,Function.comp_def] using! (continuous_neg.sqrt.continuousAt (x := (0:ℝ))).tendsto

theorem shape_iff (a : Bool) (s r v : ℝ) (hv : 0 < v) :
    (oriented a r ∧ shape a (r*v) = s) ↔ (active a s ∧ r*v = target a s) := by
  cases a
  · simp only [oriented,active,shape,target,Bool.false_eq_true,if_false,IsEmpty.forall_iff,
      and_true,true_and]
    constructor
    · rintro ⟨hr,rfl⟩
      exact ⟨(mul_ne_zero hr hv.ne').lt_or_gt,rfl⟩
    rintro ⟨hs,rfl⟩
    exact ⟨fun h => by rw [h,zero_mul] at hs;rcases hs with hs|hs <;> exact lt_irrefl 0 hs,rfl⟩
  simp only [oriented,active,shape,target,if_true,Bool.true_eq_false,false_and,or_false,
    forall_true_left]
  constructor
  · rintro ⟨⟨_,hr⟩,rfl⟩
    have h := mul_pos hr hv
    exact ⟨neg_neg_of_pos (sq_pos_of_pos h),by rw [neg_neg,sqrt_sq h.le]⟩
  rintro ⟨hs,he⟩
  have hp := pos_of_mul_pos_left (he.trans_gt (sqrt_pos_of_pos (neg_pos.mpr hs))) hv.le
  exact ⟨⟨hp.ne',hp⟩,by rw [he,sq_sqrt (by linarith),neg_neg]⟩

namespace Model

variable {a : Bool} {f : Plane → ℝ} (M : Model f a)

structure Strip (M : Model f a) (δ : ℝ) : Prop where
  pos : 0 < δ
  good : ∀ s r : ℝ, |s| ≤ δ → |r| ≤ δ → M.Good (s,r)
  lower : ∀ s r : ℝ, |s| ≤ δ → |r| ≤ δ → M.v 0 / 2 ≤ M.v (s,r)

theorem rectangle {P : Plane → Prop} (h : ∀ᶠ p in 𝓝 (0:Plane), P p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s r : ℝ, |s| ≤ δ → |r| ≤ δ → P (s,r) := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d/2,by positivity,fun s r hs hr => he ?_⟩
  rw [Prod.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero]
  exact max_lt (by linarith) (by linarith)

theorem strip : ∃ δ, M.Strip δ := by
  obtain ⟨δ,hδ,hh⟩ := rectangle (M.good.and
    (M.dv.continuousAt.eventually (lt_mem_nhds (half_lt_self M.hv))))
  exact ⟨δ,hδ,fun s r hs hr => (hh s r hs hr).1,fun s r hs hr => (hh s r hs hr).2.le⟩

end Model
end
end HeatKernel.FirstFoot.Branches
