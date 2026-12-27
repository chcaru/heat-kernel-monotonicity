/-
Every ordered list of shortest traceless turns in degree two or
three occurs in the corresponding triangle up to reflection.
-/
import SmallRanks.Chamber
import Mathlib.Data.Fin.Tuple.Sort

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians

variable {n : ℕ} {u : Vec n} {t : ℝ}

def RadiallyOrdered (t : ℝ) (u : Vec n) : Prop :=
  ∀ hu : ∑ i, u i = 0,
    AntitoneOn (fun s => density t (diag (s • u) (sum_smul_zero hu s))) (Set.Icc (0:ℝ) 1)

theorem unsort (hn : 0 < n) (ht : 0 < t) (p : Equiv.Perm (Fin n))
    (ho : RadiallyOrdered t (u ∘ p)) : RadiallyOrdered t u := by
  intro hu r hr s hs hrs
  have hv := ho ((Equiv.sum_comp p u).trans hu) hr hs hrs
  exact (diag_perm hn ht (sum_smul_zero hu s) p).symm.trans_le
    (hv.trans_eq (diag_perm hn ht (sum_smul_zero hu r) p))

theorem pair_radial (ht : 0 < t) {x : ℝ} (hc : cell false x 0) :
    RadiallyOrdered t (pair x 0) := by
  intro hu r hr s hs hrs
  have h := pair_order ht hc hr hs hrs
  simp only [Reduction.group,MatrixHeat.diag,pair_linear] at h
  exact h

theorem triple_radial (ht : 0 < t) {x y : ℝ} (hc : cell true x |y|) :
    RadiallyOrdered t (triple x y) := by
  intro hu r hr s hs hrs
  have h := triple_order ht hc hr hs hrs
  have he (a : ℝ) :
      density t (triple_reduction.group (a*x) (a*|y|)) =
        density t (triple_reduction.group (a*x) (a*y)) := by
    rcases le_total 0 y with hp|hp
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hp,mul_neg,← mirror_density ht]
  dsimp only at h
  rw [he,he] at h
  simp only [Reduction.group,MatrixHeat.diag,triple_linear] at h
  exact h

theorem span (hw : Width u) (i j : Fin n) : u i - u j ≤ 1 := by
  obtain ⟨_,hc⟩ := hw
  linarith [(hc i).2,(hc j).1]

theorem pair_sorted {u : Vec 2} (ht : 0 < t) (hu : ∑ i, u i = 0)
    (hw : Width u) (ho : Antitone u) : RadiallyOrdered t u := by
  rw [Fin.sum_univ_two] at hu
  let x := 2*π*u 0
  have h1 := ho (show (0:Fin 2) ≤ 1 by decide)
  have h2 := span hw 0 1
  have he : u = pair x 0 := by
    funext i
    fin_cases i
    · change u 0 = x/(2*π)
      unfold x
      field_simp
    change u 1 = -x/(2*π)
    unfold x
    field_simp
    nlinarith
  rw [he]
  exact pair_radial ht ⟨le_rfl,by unfold x;nlinarith [pi_pos],
    by unfold x;nlinarith [pi_pos],fun _ => rfl⟩

theorem triple_sorted {u : Vec 3} (ht : 0 < t) (hu : ∑ i, u i = 0)
    (hw : Width u) (ho : Antitone u) : RadiallyOrdered t u := by
  rw [Fin.sum_univ_three] at hu
  let x := π*(u 0-u 2)
  let y := -π*u 1
  have h1 := ho (show (0:Fin 3) ≤ 1 by decide)
  have h2 := ho (show (1:Fin 3) ≤ 2 by decide)
  have h3 := span hw 0 2
  have he : u = triple x y := by
    funext i
    fin_cases i
    · change u 0 = (x+y)/(2*π)
      unfold x y
      field_simp
      nlinarith
    · change u 1 = -2*y/(2*π)
      unfold y
      field_simp
    change u 2 = (y-x)/(2*π)
    unfold x y
    field_simp
    nlinarith
  rw [he]
  apply triple_radial ht
  refine ⟨abs_nonneg _,?_,mul_le_of_le_one_right pi_pos.le h3,by simp⟩
  rw [← abs_of_pos (by norm_num : (3:ℝ) > 0),← abs_mul,abs_le]
  unfold x y
  constructor <;> nlinarith [pi_pos]

theorem ordered (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) (hu : ∑ i, u i = 0)
    (hw : Width u) : RadiallyOrdered t u := by
  let p := Tuple.sort (-u)
  apply unsort (by omega) ht p
  have h1 : ∑ i, (u ∘ p) i = 0 := (Equiv.sum_comp p u).trans hu
  have h2 : Width (u ∘ p) := by
    obtain ⟨c,hc⟩ := hw
    exact ⟨c,fun i => hc (p i)⟩
  have h3 : Antitone (u ∘ p) := fun i j hij =>
    neg_le_neg_iff.mp (show -u (p i) ≤ -u (p j) from Tuple.monotone_sort (-u) hij)
  rcases (by omega : n = 2 ∨ n = 3) with h|h
  · subst n; exact pair_sorted ht h1 h2 h3
  subst n; exact triple_sorted ht h1 h2 h3

end
end HeatKernel.FirstFoot.SmallRanks
