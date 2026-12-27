/-
A closed system of differential inequalities on the minors of a finite
Jacobi expansion. A collision of two row labels contributes zero.
-/
import ClassicalGroups.Truncation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r m : ℕ} {K : Fin r → ℕ}

def raise (K : Fin r → ℕ) (i : Fin r) := Function.update K i (K i + 1)

def energy (K : Fin r → ℕ) := ∑ i, G.rate (K i)

def source (m : ℕ) (K : Fin r → ℕ) (t : ℝ) :=
  ∑ i, G.rate (K i+1) * G.cutMinor m (raise K i) t

theorem rise_row (K : Fin r → ℕ) (i : Fin r) (m : ℕ) (t : ℝ) :
    (Matrix.of (G.row r m t ∘ raise K i)) =
    (Matrix.of (G.row r m t ∘ K)).updateRow i (G.row r m t (K i+1)) := by
  ext j a
  by_cases h : j = i
  · subst j; simp [raise]
  simp [raise,Matrix.updateRow,Function.update_of_ne h]

def detForm (r : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin r → ℝ) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,
    Continuous.matrix_det (A := fun p : Fin r → Fin r → ℝ => Matrix.of p) continuous_id⟩

theorem cutMinor_time (m : ℕ) (K : Fin r → ℕ) (t : ℝ) :
    HasDerivAt (G.cutMinor m K) (G.source m K t - G.energy K * G.cutMinor m K t) t := by
  let A := G.row r m t ∘ K
  let D := fun i => G.rate (K i + 1) • G.row r m t (K i + 1) + (-G.rate (K i)) • A i
  have hd : HasDerivAt (fun s => G.row r m s ∘ K) D t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    apply (G.jet_time m j.rev (K i) t).congr_deriv
    simp only [D, A, row, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      jet_next, neg_mul, sub_eq_add_neg]
  have hp := ((detForm r).hasFDerivAt A).comp_hasDerivAt t hd
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hp
  apply hp.congr_deriv
  rw [source,energy,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change ((Matrix.of A).updateRow i _).det = _
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  rw [show A i = (Matrix.of A) i from rfl, Matrix.updateRow_eq_self,neg_mul,← sub_eq_add_neg]
  rw [cutMinor,G.rise_row]
  rfl

def weightedCut (m : ℕ) (K : Fin r → ℕ) (t : ℝ) :=
  exp (G.energy K * t) * G.cutMinor m K t

theorem weightedCut_time (m : ℕ) (K : Fin r → ℕ) (t : ℝ) :
    HasDerivAt (G.weightedCut m K) (exp (G.energy K * t) * G.source m K t) t := by
  have he := (((hasDerivAt_id' t).const_mul (G.energy K)).exp).mul (G.cutMinor_time m K t)
  exact he.congr_deriv (by ring)

theorem weak_raise (hk : StrictMono K) (i : Fin r) : Monotone (raise K i) := by
  intro j l h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  have := hk hlt
  simp only [raise, Function.update_apply]
  split_ifs <;> subst_vars <;> omega

theorem repeated_cut (h : ¬Function.Injective K) (m : ℕ) (t : ℝ) :
    G.cutMinor m K t = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hne⟩ := h
  exact Matrix.det_zero_of_row_eq hne (congrArg (G.row r m t) he)

def deficit (m : ℕ) (K : Fin r → ℕ) := ∑ i, (m+1 - K i)

theorem less_deficit (i : Fin r) (h : K i ≤ m) :
    deficit m (raise K i) < deficit m K := by
  apply Finset.sum_lt_sum
  · intro j _
    simp only [raise,Function.update_apply]
    split <;> subst_vars <;> omega
  exact ⟨i,mem_univ i,by simp only [raise,Function.update_self]; omega⟩

theorem weighted_mono (hs : ∀ t, 0 ≤ t → 0 ≤ G.source m K t) :
    MonotoneOn (G.weightedCut m K) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      exp (G.energy K * t) * G.source m K t) (convex_Ici 0)
      (fun t _ => (G.weightedCut_time m K t).continuousAt.continuousWithinAt)
      (fun t _ => (G.weightedCut_time m K t).hasDerivWithinAt) ?_
  rw [interior_Ici]
  exact fun t ht => mul_nonneg (exp_pos _).le (hs t (le_of_lt ht))

theorem cut_nonneg (m : ℕ) (hk : StrictMono K) :
    (∀ t, 0 ≤ t → 0 ≤ G.cutMinor m K t) ∧ MonotoneOn (G.weightedCut m K) (Set.Ici 0) := by
  induction K using WellFounded.induction (measure (deficit m)).wf with
  | h K ih =>
    by_cases hm : ∀ i, K i ≤ m
    case neg =>
      push Not at hm
      obtain ⟨i,hi⟩ := hm
      simp [MonotoneOn,weightedCut,G.zero_row i hi]
    have hh : MonotoneOn (G.weightedCut m K) (Set.Ici 0) := by
      apply G.weighted_mono
      intro t ht
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (G.rate_nn _)
      by_cases hi : Function.Injective (raise K i)
      · exact (ih (raise K i) (less_deficit i (hm i))
          ((weak_raise hk i).strictMono_of_injective hi)).1 t ht
      exact (G.repeated_cut hi _ _).ge
    refine ⟨fun t ht => ?_,hh⟩
    apply nonneg_of_mul_nonneg_right _ (exp_pos (G.energy K * t))
    exact (mul_nonneg (exp_pos _).le (G.start_nn hk m)).trans
      (hh Set.self_mem_Ici ht ht)
end Family
end
end HeatKernel.ClassicalGroups
