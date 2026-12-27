/-
The common triangle for the two degrees. In degree two we only
need its base and the functions are constant along vertical lines.
-/
import SmallRanks.Comparison

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

def cell (full : Bool) (x y : ℝ) : Prop :=
  0 ≤ y ∧ 3*y ≤ x ∧ x ≤ π ∧ (full = false → y = 0)

def inside (x y : ℝ) : Prop := 3*|y| < x ∧ x < π
def fold (full : Bool) (y : ℝ) : ℝ := if full then |y| else 0

def strip (full : Bool) (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ cell full p.2.1 p.2.2}

variable {full : Bool} {x y t T : ℝ} {p q : Scalar}

theorem cell.core (h : cell full x y) (ha : 3*y ≠ x) (hb : x ≠ π) :
    inside x y := by
  rw [inside,abs_of_nonneg h.1]
  exact ⟨lt_of_le_of_ne h.2.1 ha,lt_of_le_of_ne h.2.2.1 hb⟩

theorem inside.open_section (h : inside x y) :
    ∀ᶠ a in 𝓝 x, ∀ᶠ b in 𝓝 y, inside a b := by
  filter_upwards [Ioo_mem_nhds h.1 h.2] with a ha
  have hc : Continuous (fun b : ℝ => 3*|b|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ha.1)] with b hb using ⟨hb,ha.2⟩

theorem folded (full : Bool) (h : inside x y) : cell full x (fold full y) := by
  cases full
  · simp only [fold,Bool.false_eq_true,↓reduceIte,cell]
    exact ⟨le_rfl,by linarith [h.1,abs_nonneg y],h.2.le,by simp⟩
  simp only [fold,↓reduceIte,cell]
  exact ⟨abs_nonneg y,h.1.le,h.2.le,by simp⟩

theorem strip_compact (full : Bool) (T : ℝ) : IsCompact (strip full T) := by
  have hc : IsClosed (strip full T) := by
    have hf : IsClosed {p : ℝ × ℝ × ℝ | full = false → p.2.2 = 0} := by
      cases full
      · simpa using (isClosed_eq (continuous_snd.comp (continuous_snd :
          Continuous (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ))) (continuous_const (y := (0:ℝ))))
      simp
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
        ((isClosed_le (continuous_const.mul (continuous_snd.comp continuous_snd))
          (continuous_fst.comp continuous_snd)).inter
            ((isClosed_le (continuous_fst.comp continuous_snd) continuous_const).inter hf)))
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hc
    (s := Set.Icc 0 T ×ˢ (Set.Icc 0 π ×ˢ Set.Icc 0 π))
  intro r hr
  obtain ⟨ht,hy,hx,hp,_⟩ := hr
  exact ⟨ht,⟨by linarith,hp⟩,hy,by linarith⟩

def Top (p : Scalar) (full : Bool) (T t x y : ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 T, ∀ a b, cell full a b → p s a b ≤ p t x y

theorem Top.maximum (h : Top p full T t x y) (ht : t ∈ Set.Icc 0 T)
    (hc : cell full x y) (hi : inside x y)
    (hv : ∀ᶠ b in 𝓝 y, p t x b ≤ p t x y) : Maximum p t x y := by
  refine ⟨fun s hs => h _ ⟨hs.1,hs.2.trans ht.2⟩ x y hc,?_,hv⟩
  change ∀ᶠ a in 𝓝 x, p t a y ≤ p t x y
  filter_upwards [hi.open_section] with a ha
  exact h t ht _ _ ⟨hc.1,(by simpa [abs_of_nonneg hc.1] using ha.self_of_nhds.1.le),
    ha.self_of_nhds.2.le,hc.2.2.2⟩

theorem Top.horizontal (h : Top p full T t x y) (ht : t ∈ Set.Icc 0 T)
    (hc : cell full x y) (hi : inside x y)
    (he : ∀ b, p t x b = p t x (fold full b)) : Maximum p t x y := by
  apply h.maximum ht hc hi
  filter_upwards [hi.open_section.self_of_nhds] with b hb
  rw [he b]
  exact h t ht _ _ (folded full hb)

theorem Top.vertical (h : Top q full T t x y) (ht : t ∈ Set.Icc 0 T)
    (hc : cell full x y) (hi : inside x y) (hy : 0 < y) : Maximum q t x y := by
  apply h.maximum ht hc hi
  filter_upwards [hi.open_section.self_of_nhds,lt_mem_nhds hy] with b hb hp
  exact h t ht _ _ ⟨le_of_lt hp,by simpa [abs_of_pos hp] using hb.1.le,hb.2.le,
    fun h0 => False.elim (hy.ne' (hc.2.2.2 h0))⟩

end
end HeatKernel.FirstFoot.SmallRanks
