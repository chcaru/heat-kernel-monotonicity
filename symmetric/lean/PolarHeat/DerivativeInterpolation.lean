/-
A fixed derivative test at finitely many prescribed times, with a strict sign at all small times.
-/
import PolarHeat.DerivativeElimination

open Real Finset Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Samples

variable (D : ℝ → ℝ → ℝ) {a b : ℝ} {S : Set ℝ}

variable {D}

lemma Separate.probe (h : Separate D) (f : S.Finite) (hc : a ∈ Set.Ioc (0:ℝ) 1) :
    ∃ b ∈ Set.Ioo (0:ℝ) a, ∃ F, Probe D S b F := by
  induction S, f using Set.Finite.induction_on generalizing a with
  | empty =>
    obtain ⟨b,hb,he⟩ := exists_between hc.1
    exact ⟨b,⟨hb,he⟩,_,h.sample ⟨hb,he.trans_le hc.2⟩⟩
  | @insert t S _ _ ih =>
    obtain ⟨b,⟨hb,he⟩,G,g⟩ := ih hc
    by_cases hg : G t = 0
    · exact ⟨b,⟨hb,he⟩,G,g.1,Set.forall_mem_insert.mpr ⟨hg,g.2.1⟩,g.2.2⟩
    obtain ⟨d,⟨hd,hl⟩,F,p⟩ := ih (a := b) ⟨hb,he.le.trans hc.2⟩
    exact ⟨d,⟨hd,hl.trans he⟩,_,h.eliminate ⟨hd,hl.trans (he.trans_le hc.2)⟩
      ⟨hl,he.trans_le hc.2⟩ p g hg⟩

theorem Separate.test (h : Separate D) (f : S.Finite) :
    ∃ (I : Type) (_ : Fintype I) (w u : I → ℝ),
      (∀ i, u i ∈ Set.Ioo (0:ℝ) 1) ∧ (∀ t ∈ S, ∑ i, w i * D (u i) t = 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ i, w i * D (u i) t < 0 := by
  obtain ⟨b,hb,F,⟨I,d,w,u,hu,hF⟩,hs,hf⟩ := h.probe f ⟨zero_lt_one,le_rfl⟩
  refine ⟨I,d,w,u,hu,fun t ht => (hF t).symm.trans (hs _ ht),?_⟩
  filter_upwards [h.1 b hb,hf.eventually (lt_mem_nhds zero_lt_one)] with t ht he
  rw [← hF]
  exact ((div_pos_iff.mp he).resolve_left fun h' => ht.not_ge h'.2.le).1

end Samples

end
end PolarHeat.Riemann
