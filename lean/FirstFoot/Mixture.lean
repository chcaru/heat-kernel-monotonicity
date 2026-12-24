/-
Pass from the atomwise mixture underlying (5) to the centered mean. Integrability
of the mixed law and the distinguished component suffices for Fubini.
-/
import FirstFoot.IntegerLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

theorem centered (p : IntegerLaw) :
    HasSum (fun j : ℤ => ((j:ℝ)-1)*p.mass j) (p.mean-1) := by
  refine (p.integrable.hasSum.sub p.probability).congr_fun fun j => ?_
  ring

/-- Decomposition of a distribution at every integer, with the positive
mixture weights as inputs. There is no identity of expectations in this definition. -/
structure Mixture (p q : IntegerLaw) (η : ℝ) (d : ℤ → ℝ) (r : ℤ → IntegerLaw) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  atoms : ∀ j, HasSum (fun i => d i * (r i).mass j) (p.mass j - η*q.mass j)

theorem Mixture.centered_mean {p q : IntegerLaw} {η : ℝ} {d : ℤ → ℝ} {r : ℤ → IntegerLaw}
    (h : p.Mixture q η d r) :
    HasSum (fun i => d i * ((r i).mean - 1)) (p.mean - 1 - η*(q.mean - 1)) := by
  let f := fun z : ℤ × ℤ => ((z.1:ℝ)-1) * (d z.2 * (r z.2).mass z.1)
  let m := fun j : ℤ => ((j:ℝ)-1) * (p.mass j - η*q.mass j)
  have hm : HasSum m (p.mean - 1 - η*(q.mean - 1)) := by
    refine (p.centered.sub (q.centered.mul_left η)).congr_fun fun j => ?_
    unfold m
    ring
  have hrow (j : ℤ) : HasSum (fun i => f (j,i)) (m j) := (h.atoms j).mul_left _
  have hcol (i : ℤ) : HasSum (fun j => f (j,i)) (d i * ((r i).mean-1)) := by
    refine ((r i).centered.mul_left (d i)).congr_fun fun j => ?_
    unfold f
    ring
  have habs (j : ℤ) : HasSum (fun i => |f (j,i)|) |m j| := by
    have hn := (h.atoms j).nonneg fun i => mul_nonneg (h.nonneg i) ((r i).positive j)
    unfold m
    rw [abs_mul, abs_of_nonneg hn]
    refine ((h.atoms j).mul_left |(j:ℝ)-1|).congr_fun fun i => ?_
    unfold f
    rw [abs_mul, abs_of_nonneg (mul_nonneg (h.nonneg i) ((r i).positive j))]
  have hs : Summable f := by
    refine summable_abs_iff.mp ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun j => (habs j).summable, ?_⟩)
    exact hm.summable.abs.congr fun j => (habs j).tsum_eq.symm
  have htot : HasSum f (p.mean - 1 - η*(q.mean - 1)) := by
    rw [← hm.tsum_eq, ← show ∑' z, f z = ∑' j, m j by
      rw [hs.tsum_prod]
      exact tsum_congr fun j => (hrow j).tsum_eq]
    exact hs.hasSum
  exact ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr htot).prod_fiberwise hcol

end IntegerLaw

end
end HeatKernel.FirstFoot
