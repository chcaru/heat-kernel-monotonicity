/-
Elimination at one more time preserves the innermost sample as leading term.
-/
import PolarHeat.DerivativeSamples

open Real Finset Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Samples

variable (D : ℝ → ℝ → ℝ) {a b : ℝ} {S : Set ℝ}

variable {D} {F G : ℝ → ℝ} {u : ℝ}

lemma Separate.eliminate (h : Separate D) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : b ∈ Set.Ioo a 1) (p : Probe D S a F) (q : Probe D S b G) (hg : G u ≠ 0) :
    Probe D (insert u S) a (fun t => F t - F u / G u * G t) := by
  obtain ⟨⟨I,_,w,x,hx,hf⟩,pf,lf⟩ := p
  obtain ⟨⟨J,_,v,y,hy,hg'⟩,pg,lg⟩ := q
  refine ⟨⟨I ⊕ J,inferInstance,Sum.elim w (fun j => -(F u / G u) * v j),Sum.elim x y,
    by rintro (i|j);exact hx i;exact hy j,?_⟩,?_,?_⟩
  · intro t
    dsimp only
    rw [Fintype.sum_sum_type,hf t,hg' t,sub_eq_add_neg,← neg_mul,mul_sum]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc]
  · intro t ht
    dsimp only
    rcases ht with (rfl|ht)
    · rw [div_mul_cancel₀ _ hg,sub_self]
    rw [pf t ht,pg t ht,mul_zero,sub_zero]
  have l := lf.sub ((lg.mul (h.2 a ha b hb)).const_mul (F u / G u))
  rw [mul_zero,mul_zero,sub_zero] at l
  apply l.congr'
  filter_upwards [h.1 b ⟨ha.1.trans hb.1,hb.2⟩] with t ht
  rw [div_mul_div_cancel₀ ht.ne,sub_div,mul_div_assoc (F u / G u)]

end Samples

end
end PolarHeat.Riemann
