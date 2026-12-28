/-
Recover the polynomial for each shell of the charge-one series.
-/
import ClassicalGroups.SliceSpin

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets
open Lattice (Fiber)

namespace Plan
variable {p : Plan} {h : ℕ}

theorem cap31 (hp : p.accepts = true) : p.R ≤ 31 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact hp.1.2

theorem shell_eq (hp : p.accepts = true) (hr : r ≤ p.R) (ho : r%2 = 1)
    (hH : p.m+h ≤ 16) (T : ℝ) :
    ∑ v : Spin p.m, (if address p.M v = p.M*r+1 then (jetEval T v h).det else 0) =
      CentralCheck.weight p.m h * ∑ v ∈ shell p.m r, (jet v.val (p.m+h) T).det := by
  rw [← sum_filter,mul_sum]
  refine sum_bij (fun v hv => ⟨unpack v,((addresses hp hr ho v).mp (mem_filter.mp hv).2).2⟩)
    ?_ ?_ ?_ ?_
  · intro v hv
    rw [in_shell (hr.trans (cap31 hp))]
    exact ((addresses hp hr ho v).mp (mem_filter.mp hv).2).1
  · intro v _ w _ h
    exact unpack_inj (congrArg Subtype.val h)
  · intro v hv
    have he := (in_shell (hr.trans (cap31 hp)) _).mp hv
    have hl := hr.trans (cap31 hp)
    obtain ⟨w,hw⟩ := exists_spin v.val (by omega)
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,(addresses hp hr ho w).mpr (by
      rw [hw];exact ⟨he,v.property⟩)⟩,Subtype.ext hw⟩
  exact fun v _ => determinant_eq hH v T

def represents (p : Plan) (h : ℕ) (cs : Rows) :=
  p.accepts = true ∧ p.budget h = true ∧
  (∀ j < p.samples, (p.trial j).correct = true) ∧
  ∀ j < p.samples, (p.trial j).inspect ((p.trial j).value h) 1 cs = true

theorem polynomial_row {c : Coeffs} (hp : p.accepts = true) (hb : p.budget h = true)
    (hr : r ≤ p.R) (ho : r%2 = 1)
    (hc : ∀ j < p.samples, (p.trial j).correct = true)
    (ht : ∀ j < p.samples, (p.trial j).test ((p.trial j).value h) r c = true) (x : ℝ) :
    (CentralCheck.weight p.m h:ℝ) * ∑ v ∈ shell p.m r, (jet v.val (p.m+h) x).det = atReal x c :=
  (shell_eq hp hr ho (budget_ok hb).2.1 x).symm.trans (recovered hb hr hc ht x)

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
