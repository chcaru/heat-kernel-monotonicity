/-
Transfer the integer samples to an identity of real polynomials.
-/
import ClassicalGroups.CoefficientCap

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

namespace Plan
variable {p : Plan} {h : ℕ}

theorem recovered {c : Coeffs} (hb : p.budget h = true) (hr : r ≤ p.R)
    (hc : ∀ j < p.samples, (p.trial j).correct = true)
    (ht : ∀ j < p.samples, (p.trial j).test ((p.trial j).value h) r c = true) (x : ℝ) :
    ∑ v : Spin p.m, (if address p.M v = p.M*r+1 then (jetEval x v h).det else 0) =
      atReal x c := by
  obtain ⟨hs,hH,h4,hm⟩ := budget_ok hb
  have he := identify (p:=p) (a:=coeff (m:=p.m) h) (d:=fun i => degreeOf h i.2.2)
    (e:=fun i => address p.M i.1) (r:=r) (v:=fun j => (p.trial j).value h)
    hs hm (fun _ _ => degree_bound h4 _) (fun j hj =>
      (p.trial j).decoded hH (hc _ hj) hr) ht x
  rw [← he]
  simp only [Index,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : address p.M v = p.M*r+1 <;> simp [hv,jet_eval]

theorem inspect_spec {v : ℕ} {cs : Rows} (h : p.inspect v r cs = true) :
    (cs = [] ∧ p.R < r) ∨ ∃ c l, cs = c::l ∧ r ≤ p.R ∧
      p.test v r c = true ∧ p.inspect v (r+2) l = true := by
  cases cs with
  | nil => exact Or.inl ⟨rfl,by simpa [inspect] using h⟩
  | cons c l =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Or.inr ⟨c,l,rfl,h.1.1,h.1.2,h.2⟩

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
