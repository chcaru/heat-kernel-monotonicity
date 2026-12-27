/-
At a collision pull powers of the separation out of the ordinary
alternant. Within each cluster all lower orders are present, so
replacing samples by forward differences preserves its determinant.
-/
import FirstFoot.WeylPlain

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def sample (m : Fin n → ℤ) (x e : ℝ) (k : ℕ) :=
  fun j => oscillation (m j) x * oscillation (m j) e ^ k

def difference (m : Fin n → ℤ) (x e : ℝ) (k : ℕ) :=
  fun j => oscillation (m j) x * (oscillation (m j) e - 1)^k

theorem diff_row (m : Fin n → ℤ) (x e : ℝ) (k : ℕ) :
    difference m x e k =
      (∑ l ∈ range k, ((-1:ℂ)^(k-l) * (k.choose l:ℂ)) • sample m x e l) +
      sample m x e k := by
  funext j
  simp only [difference,sub_eq_add_neg,add_pow,sum_range_succ,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sample]
  simp only [tsub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  ring

theorem det_add_lower (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (v : ℕ → Fin n → ℂ) (c : ℕ → ℂ) (S : Finset ℕ)
    (h : ∀ k ∈ S, ∃ j, j ≠ i ∧ v k = M j) :
    (M.updateRow i ((∑ l ∈ S, c l • v l) + M i)).det = M.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    obtain ⟨j,hj,he⟩ := h k (mem_insert_self _ _)
    rw [sum_insert hk,add_assoc,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,
      he,Matrix.det_updateRow_eq_zero hj,mul_zero,zero_add]
    exact ih fun l hl => h l (mem_insert_of_mem hl)

def cluster (m : Fin n → ℤ) (u : Vec n) (e : ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i => if i ∈ S then difference m (u i) e (orders u i)
                     else sample m (u i) e (orders u i)

theorem osc_wall (k : ℤ) {x y : ℝ} (h : Int.fract x = Int.fract y) :
    oscillation k x = oscillation k y := by
  have hw : sin (π*(x-y)) = 0 := (wall_fract _ _).mpr h
  have he : zeta x = zeta y := sub_eq_zero.mp (by rw [(half_pair _ _).1,hw]; simp)
  rw [← oscillation_zpow,he,oscillation_zpow]

theorem cluster_det (m : Fin n → ℤ) (u : Vec n) (e : ℝ) (S : Finset (Fin n)) :
    (cluster m u e S).det = (cluster m u e ∅).det := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · rw [he]
    obtain ⟨i,hi,hm⟩ := exists_min_image S (orders u) hs
    let M := cluster m u e (S.erase i)
    have ha : cluster m u e S = M.updateRow i (difference m (u i) e (orders u i)) := by
      ext a j
      by_cases hh : a = i
      · subst a; simp [cluster,hi]
      simp [M,cluster,Matrix.updateRow_apply,hh]
    have hb : sample m (u i) e (orders u i) = M i := by funext j; simp [M,cluster]
    rw [ha,← ih _ (erase_ssubset hi),diff_row,hb]
    apply det_add_lower
    intro k hk
    have hl := mem_range.mp hk
    obtain ⟨j,he,hj⟩ := complete u i k hl
    have hn : j ∉ S := fun h => hl.not_ge ((hm j h).trans_eq hj)
    refine ⟨j,ne_of_mem_of_not_mem hi hn |>.symm,?_⟩
    funext l
    simp [M,cluster,hn,hj,sample,osc_wall (m l) he]

end
end HeatKernel.FirstFoot.Weyl
