/-
The total mass of the positive weights is forced by the atomwise
mixture. Summability of this mass permits integration after folding.
-/
import FirstFoot.Mixture

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {p q : IntegerLaw} {η : ℝ} {d : ℤ → ℝ} {r : ℤ → IntegerLaw}

theorem Mixture.total (hm : p.Mixture q η d r) : HasSum d (1-η) := by
  let f := fun z : ℤ × ℤ => d z.2 * (r z.2).mass z.1
  have hs := p.probability.sub (q.probability.mul_left η)
  rw [mul_one] at hs
  have hu : Summable f := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (hm.nonneg z.2)
      ((r z.2).positive z.1))).mpr ⟨fun j => (hm.atoms j).summable,?_⟩
    exact hs.summable.congr fun j => (hm.atoms j).tsum_eq.symm
  have htot : HasSum f (1-η) := by
    rw [← hs.tsum_eq, ← show ∑' z, f z = ∑' j, (p.mass j-η*q.mass j) by
      rw [hu.tsum_prod]
      exact tsum_congr fun j => (hm.atoms j).tsum_eq]
    exact hu.hasSum
  refine ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr htot).prod_fiberwise fun i => ?_
  have h := (r i).probability.mul_left (d i)
  rw [mul_one] at h
  exact h

end IntegerLaw

end
end HeatKernel.FirstFoot
