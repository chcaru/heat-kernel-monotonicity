/-
The two collision values on the single-coordinate ray.
-/
import ClassicalGroups.TraceSum

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def tip (i : Fin n) (r : ℝ) := r • column i

theorem tip_val (i j : Fin n) (r : ℝ) :
    (tip i r).2 j = if j = i then r else 0 := by simp [tip,column,ei,Pi.single_apply]

theorem tip_same (h : i ≠ j) (hk : i ≠ k) (r : ℝ) :
    (tip i r).2 j = (tip i r).2 k := by simp [tip_val,h.symm,hk.symm]

theorem tip_admissible (i : Fin n) : ∀ᶠ r in 𝓝 (0:ℝ), Admissible (tip i r) := by
  have h : ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → ¬ Lattice.wall r :=
    eventually_nhdsWithin_iff.mp (EdgeJets.punctured.mono (fun _ hx => hx.1))
  filter_upwards [h] with r hr
  intro a b
  by_cases he : r = 0
  · left;simp [gap,tip_val,he]
  have ht := hr he
  have hn : ¬ Lattice.wall (-r) := by simpa [Lattice.wall] using ht
  simp only [gap,tip_val]
  split_ifs <;> simp [ht,hn]

namespace Family

variable (F : Family n)

theorem A_first_eq (h : i ≠ j) (h' : k ≠ j) (he : z.2 i = z.2 k) :
    F.A i j z = F.A k j z := by
  by_cases ht : i = k
  · rw [ht]
  exact F.A_equal ⟨h,h'.symm,ht⟩ he

theorem A_last_eq (h : i ≠ j) (h' : i ≠ k) (he : z.2 j = z.2 k) :
    F.A i j z = F.A i k z := by
  rw [F.A_swap h,F.A_swap h']
  exact F.A_first_eq h.symm h'.symm he

theorem A_tip (h : Triple i j k) {a b : Fin n} (ha : i ≠ a) (hb : i ≠ b)
    (hab : a ≠ b) (r : ℝ) : F.A a b (tip i r) = F.A j k (tip i r) := by
  by_cases hj : b = j
  · subst b
    rw [F.A_swap hab]
    exact F.A_last_eq hab.symm h.jk (tip_same ha h.ik r)
  rw [F.A_first_eq hab (Ne.symm hj) (tip_same ha h.ij r)]
  exact F.A_last_eq (Ne.symm hj) h.jk (tip_same hb h.ik r)

def X (i j : Fin n) (r : ℝ) := F.A i j (tip i r)

def Y (i j k : Fin n) (r : ℝ) := F.A j k (tip i r)

theorem ray_A (a b i : Fin n) :
    ContDiff ℝ ∞ (fun r => F.A a b (tip i r)) :=
  (F.A_smooth a b).comp (by unfold tip;fun_prop)

theorem ray_D (a b i : Fin n) (r : ℝ) :
    deriv (fun x => F.A a b (tip i x)) r = D (column i) (F.A a b) (tip i r) := by
  simpa only [D,tip,zero_add] using! (d_line (diff (F.A_smooth a b)) 0 (column i) r).deriv

end Family
end
end HeatKernel.FirstFoot.Branches
