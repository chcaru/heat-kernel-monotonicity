/-
Dominance by an explicit symmetric reference for sums of independent differences.
-/
import FirstFoot.DecreasingSymbol

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def Reference (p : IntegerLaw) := 0 < p.mass 0 ∧ ∃ s, Matched s p ∧ s.DecreasingSymbol

variable {p q : IntegerLaw} {f g : ℕ → IntegerLaw}

theorem zero_plus (hp : 0 < p.mass 0) (hq : 0 < q.mass 0) : 0 < (p.plus q).mass 0 :=
  (mul_pos hp hq).trans_le (by simpa using p.plus_lower q 0 0)

theorem Reference.plus (hp : p.Reference) (hq : q.Reference) : (p.plus q).Reference := by
  obtain ⟨hp0,a,ha,he⟩ := hp
  obtain ⟨hq0,b,hb,hf⟩ := hq
  exact ⟨zero_plus hp0 hq0,a.plus b,ha.plus hb,he.plus hf⟩

theorem Reference.negative (hq : q.Reference) (hp : ∀ θ ∈ Set.Ioo 0 π, p.oddPart θ < 0) :
    p.restricted q < 0 := by
  obtain ⟨h0,s,hs,he⟩ := hq
  exact sign_transfer hs.order h0 he.sym hp he.strict

theorem Active.plus (hf : Active f) (hg : Active g) : Active fun i => (f i).plus (g i) :=
  ⟨fun i => zero_plus (hf.zero i) (hg.zero i),
    Summable.of_nonneg_of_le (fun i => ((f i).plus (g i)).size_nonneg)
      (fun i => (f i).size_plus (g i)) (hf.cost.add hg.cost)⟩

theorem Active.flip (hf : Active f) : Active fun i => (f i).flip :=
  ⟨fun i => by simpa [IntegerLaw.flip] using hf.zero i,
    hf.cost.congr fun i => (f i).size_flip.symm⟩

theorem Active.reference (hf : Active f) (hg : Active g)
    (h : ∀ i, Matched (g i) (f i))
    (hd : ∀ i, ((g i).plus (g i).flip).DecreasingSymbol) :
    (hf.plus hg.flip).law.Reference := by
  let hc := hg.plus hg.flip
  exact ⟨(hf.plus hg.flip).mass_zero,hc.law,
    hc.matched (hf.plus hg.flip) (fun i => (h i).plus (Matched.refl (h i).lower.flip)),
    hc.decreasing hd⟩

theorem mean_flip (p : IntegerLaw) : p.flip.mean = -p.mean := by
  refine p.flip.integrable.hasSum.unique
    (((Equiv.neg ℤ).hasSum_iff.mpr p.integrable.hasSum).neg.congr_fun fun i => ?_)
  simp [flip]

end IntegerLaw

end
end HeatKernel.FirstFoot
