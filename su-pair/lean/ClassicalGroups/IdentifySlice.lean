/-
Combine the block tests into an identity for any real inverse time.
-/
import ClassicalGroups.ReadSample

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

namespace Plan

variable {ι : Type} {u : Finset ι} {a : ι → ℤ} {d e : ι → ℕ} {p : Plan}
theorem identify {v : ℕ → ℕ} {c : Coeffs} (hp : 0 < p.samples)
    (hm : 2*(∑ i ∈ u, |a i|) < p.base^p.samples) (hd : ∀ i ∈ u, d i ≤ p.degree)
    (he : ∀ j < p.samples, (p.trial j).Residue r (v j) u a d e)
    (hc : ∀ j < p.samples, (p.trial j).test (v j) r c = true) (x : ℝ) :
    ∑ i ∈ u, (if e i = p.M*r+1 then (a i:ℝ)*x^d i else 0) = atReal x c := by
  have hz := hc 0 hp
  rw [show p.trial 0 = p from rfl] at hz
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hz
  have hh : ∀ i ∈ u, d i < p.degree+1 := fun i hi => Nat.lt_succ_iff.mpr (hd i hi)
  rw [← slot_sum x hh]
  refine many (z:=fun i => (p.trial i).base) (pow_pos p.positive _) p.separated
    (fun i => (p.trial i).positive) p.trial_product hz.1.1.1 hz.1.1.2
    (fun l _ => by linarith only [slot_bound (u:=u) (a:=a) d e (p.M*r+1) l,hm]) ?_ x
  intro j hj
  have hu : p.base ≤ (p.trial j).base := by
    rw [trial_base];exact le_mul_of_one_le_right p.positive.le (one_le_pow₀ (by norm_num))
  have hm' := hm.trans_le (pow_le_pow_left₀ p.positive.le hu p.samples)
  have hg := sample (p:=p.trial j) hp hm' hd (he j hj) (hc j hj)
  have ht := slot_sum (a:=a) (e:=e) (k:=p.M*r+1) (p.trial j).base hh
  simp only [Int.cast_id] at ht
  exact ht.trans hg

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
