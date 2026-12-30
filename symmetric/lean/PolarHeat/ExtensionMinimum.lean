/-
The two strict comparisons on a half-spin quotient and their complete minimizing sets.
-/
import PolarHeat.SpinSelection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

lemma six_cost (hr : 0 < r) (hm : 0 < m) :
    halfCost 5 r 0 0 m < mixedCost 5 r 0 0 m := by
  apply (div_lt_div_iff_of_pos_right hr).mpr
  norm_num [middlePrice,halfPrice]
  linarith

lemma eight_cost (hr : 0 < r) (hm : 0 < m) (hn : 7 ≤ n) :
    mixedCost n r 0 0 m < halfCost n r 0 0 m := by
  apply (div_lt_div_iff_of_pos_right hr).mpr
  have ha : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hb := mul_nonneg (show 0 ≤ (n:ℝ)-7 by linarith) (show 0 ≤ (n:ℝ)*m by positivity)
  unfold middlePrice halfPrice
  linarith

lemma extension_le (f : Fin (n+1) → V) : extension f ≤ half f :=
  sup_le_sup (even_le _) le_rfl

namespace Dispersion
variable (h : Dispersion r 0 0 m f R)
include h

theorem ext_mixed (hn : 7 ≤ n) (hm : 0 < m) :
    Attained (extension f) R (mixedCost n r 0 0 m) ∧
    ∀ x, integerOn (extension f) x → x ≠ 0 →
      (energy R x = mixedCost n r 0 0 m ↔ Middle f x) := by
  have hb (x) (hx : integerOn (extension f) x) (hi : ¬integerOn (cube f) x) :=
    (eight_cost h.positive hm hn).trans_le (h.half_bound (on_extension.mp hx).1 hi).1
  obtain ⟨x,hx,hnx,he⟩ := (h.mid_attained (by omega)).exists_min
  refine ⟨⟨fun y hy hny => ?_,x,fun _ hz => hx _ (extension_le _ hz),hnx,he⟩,fun y hy hny => ?_⟩
  · by_cases hi : integerOn (cube f) y
    · exact (h.mid_bound (extension_integral hy hi) hny).1
    exact (hb _ hy hi).le
  by_cases hi : integerOn (cube f) y
  · exact (h.mid_bound (extension_integral hy hi) hny).2
  refine ⟨fun e => ((hb _ hy hi).ne' e).elim,?_⟩
  rintro ⟨i,j,he,hf⟩
  rw [mixedCost,eq_div_iff h.positive.ne',mul_comm,h.formula,hf,price_duad he]

theorem ext_half (he : Even (n+1)) (hs : halfCost n r 0 0 m < mixedCost n r 0 0 m) :
    Attained (extension f) R (halfCost n r 0 0 m) ∧
    ∀ x, integerOn (extension f) x → x ≠ 0 →
      (energy R x = halfCost n r 0 0 m ↔ ∃ p, selected p ∧ x = signedSpin r f p) := by
  obtain ⟨p,hp⟩ := selected_exists n
  have hb (x) (hx : integerOn (extension f) x) (hn : x ≠ 0) (hi : integerOn (cube f) x) :=
    hs.trans_le (h.mid_bound (extension_integral hx hi) hn).1
  refine ⟨⟨fun x hx hn => ?_,_,(h.spin_select he).mpr hp,h.signed_nonzero _,h.spin_energy _⟩,
    fun x hx hn => ⟨fun h₀ => ?_,?_⟩⟩
  · by_cases hi : integerOn (cube f) x
    · exact (hb _ hx hn hi).le
    exact (h.half_bound (on_extension.mp hx).1 hi).1
  · have hi := fun hu => (hb _ hx hn hu).ne' h₀
    obtain ⟨q,rfl⟩ := (h.half_bound (on_extension.mp hx).1 hi).2.mp h₀
    exact ⟨q,(h.spin_select he).mp hx,rfl⟩
  rintro ⟨q,_,rfl⟩
  exact h.spin_energy q

end Dispersion

end
end PolarHeat.ClassicalType
