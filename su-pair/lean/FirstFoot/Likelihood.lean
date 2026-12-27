/-
Composition of likelihood ratios without a common-support assumption.
A positive term on the adverse diagonal forces both intermediate masses
to be positive. The cone is closed under pointwise limits.
-/
import FirstFoot.Minor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


variable {a b : ℤ → ℝ} {p q r s : IntegerLaw}

theorem Below.refl (a : ℤ → ℝ) : Below a a := by
  intro i j _
  exact (mul_comm _ _).ge

theorem IntegerLaw.exists_pos (p : IntegerLaw) : ∃ k, 0 < p.mass k := by
  by_contra! h
  exact (not_le.mpr one_pos) (p.probability.nonpos h)

theorem Below.trans (hp : Below p.mass q.mass) (hq : Below q.mass r.mass) :
    Below p.mass r.mass := by
  intro i j hij
  have hzero := mul_nonneg (p.positive i) (r.positive j)
  rcases (p.positive j).eq_or_lt with h|hj
  · rwa [← h,zero_mul]
  rcases (r.positive i).eq_or_lt with h|hi
  · rwa [← h,mul_zero]
  have left (k : ℤ) (hk : 0 < q.mass k) (hki : i < k) : 0 < q.mass i :=
    pos_of_mul_pos_left ((mul_pos hk hi).trans_le (hq _ _ hki)) (r.positive k)
  have right (k : ℤ) (hk : 0 < q.mass k) (hkj : k < j) : 0 < q.mass j :=
    pos_of_mul_pos_right ((mul_pos hj hk).trans_le (hp _ _ hkj)) (p.positive k)
  have hj' : 0 < q.mass j := by
    obtain ⟨k,hk⟩ := q.exists_pos
    rcases lt_or_ge k j with h|h
    · exact right k hk h
    exact right i (left k hk (hij.trans_le h)) hij
  have hi' := left j hj' hij
  apply le_of_mul_le_mul_right _ (mul_pos hi' hj')
  have h := mul_le_mul (hp _ _ hij) (hq _ _ hij)
    (mul_nonneg hj'.le hi.le) (mul_nonneg (p.positive i) hj'.le)
  linarith only [h]

theorem Below.plus_left (h : Below p.mass q.mass) (hr : PF r) :
    Below (r.plus p).mass (r.plus q).mass := by
  intro i j hij
  simp only [r.plus_comm p,r.plus_comm q]
  exact h.plus hr _ _ hij

theorem Below.convolve (h : Below p.mass r.mass) (g : Below q.mass s.mass)
    (hq : PF q) (hr : PF r) : Below (p.plus q).mass (r.plus s).mass :=
  (h.plus hq).trans (g.plus_left hr)

theorem Below.limit {u v : ℕ → ℤ → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (a i)))
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (b i)))
    (h : ∀ n, Below (u n) (v n)) : Below a b := by
  intro i j hij
  exact le_of_tendsto_of_tendsto' ((hu j).mul (hv i)) ((hu i).mul (hv j))
    fun n => h n _ _ hij

structure Matched (p q : IntegerLaw) : Prop where
  lower : PF p
  upper : PF q
  order : Below p.mass q.mass

theorem Matched.plus (hp : Matched p q) (hr : Matched r s) :
    Matched (p.plus r) (q.plus s) :=
  ⟨hp.lower.plus hr.lower, hp.upper.plus hr.upper, hp.order.convolve hr.order hr.lower hp.upper⟩

theorem Matched.refl (hp : PF p) : Matched p p := ⟨hp,hp,Below.refl _⟩

theorem Matched.point : Matched IntegerLaw.point IntegerLaw.point := Matched.refl PF.point

end
end HeatKernel.FirstFoot
