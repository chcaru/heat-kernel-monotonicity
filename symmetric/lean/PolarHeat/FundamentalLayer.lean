/-
Every nonzero integral frequency splits into an upper level set and a compatible integral remainder.
-/
import PolarHeat.FundamentalPairing

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

def Above (e : Fin n → V) (s : Finset (Fin n)) (x : V) :=
  ∀ i ∈ s, ∀ j ∉ s, projection e x j ≤ projection e x i

lemma difference (hx : integerOn (coroots e) x) (hy : integerOn (coroots e) y) :
    integerOn (coroots e) (x-y) := by
  intro z hz
  obtain ⟨a,ha⟩ := hx _ hz
  obtain ⟨b,hb⟩ := hy _ hz
  exact ⟨a-b,by rw [inner_sub_left,ha,hb,Int.cast_sub]⟩

lemma step_gap (hx : integerOn (coroots e) x) (ht : projection e x j < projection e x i) :
    projection e x j + 1 ≤ projection e x i := by
  obtain ⟨a,ha⟩ := spacing hx i j
  have ha' : (0:ℝ) < a := by linarith
  have hh : (1:ℝ) ≤ a := by exact_mod_cast (Int.add_one_le_of_lt (show (0:ℤ) < a by exact_mod_cast ha'))
  linarith

theorem Frame.layer (h : Frame r e) (hx : integerOn (coroots e) x) (hn : x ≠ 0) :
    ∃ (s : Finset (Fin n)) (y : V), 0 < s.card ∧ s.card < n ∧
      x = omega r e s + y ∧ integerOn (coroots e) y ∧ Above e s y := by
  haveI : NeZero n := ⟨by have := h.rank;omega⟩
  obtain ⟨u,-,hu⟩ := exists_max_image univ (projection e x) univ_nonempty
  let s := univ.filter fun i => projection e x i = projection e x u
  have hm (i) : i ∈ s ↔ projection e x i = projection e x u := by simp [s]
  have hs : s.card < n := by
    refine lt_of_lt_of_eq ?_ (show #(univ : Finset (Fin n)) = n by simp)
    apply card_lt_card (ssubset_iff_of_subset (subset_univ s) |>.mpr ?_)
    by_contra! he
    obtain ⟨i,j,hij⟩ := h.spread hn
    exact hij (((hm i).mp (he i (mem_univ _))).trans ((hm j).mp (he j (mem_univ _))).symm)
  refine ⟨s,x-omega r e s,card_pos.mpr ⟨u,(hm u).mpr rfl⟩,hs,(add_sub_cancel _ _).symm,
    difference hx (h.charge s).root,?_⟩
  intro i hi j hj
  have ht := step_gap hx ((hu j (mem_univ _)).lt_of_ne (mt (hm _).mpr hj))
  have he (l) : projection e (x-omega r e s) l =
      projection e x l - projection e (omega r e s) l := inner_sub_right ..
  rw [he,he,h.omega_coord,h.omega_coord,if_pos hi,if_neg hj,(hm _).mp hi]
  linarith

end
end PolarHeat.TypeA
