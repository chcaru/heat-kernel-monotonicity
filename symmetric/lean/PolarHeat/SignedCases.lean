/-
All ranks and central forms in signed coordinates. The parameter n is
one less than the rank. D3 is presented in A3 coordinates.
-/
import PolarHeat.AllD4
import PolarHeat.RankTwo
import PolarHeat.HalfBounds
import PolarHeat.GrassmannianTest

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


/-- Rank, low-rank conventions, and the one datum about the Cartan
multiplicity table needed when the uncorrected derivative cancels. -/
structure Range (n : ℕ) (s l m : ℝ) : Prop where
  rank : 1 ≤ n
  small : n ≤ 2 → 0 < s ∨ 0 < l
  B3 : n = 2 → l = 0 → s = 2*m → m = 1

def base (f : Fin (n+1) → V) (l : ℝ) := if 0 < l then cube f else even f

def Listed (f : Fin (n+1) → V) (s l : ℝ) (L : Submodule ℤ V) : Prop :=
  n = 1 ∨ n = 3 ∧ s = 0 ∧ l = 0 ∨ L = cube f

theorem Data.positive_form (d : Data r s l m f R L) (h : Range n s l m)
    (hl : Listed f s l L) : PositiveForm R L := by
  rcases hl with rfl | ⟨rfl,rfl,rfl⟩ | he
  · exact d.rank_two (h.small (by decide))
  · exact d.all_D4
  exact d.box he

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {G : ℝ → V → ℝ}

theorem Data.alternative (d : Data r s l m f R L) (h : Range n s l m)
    (c : CentralTests R L (base f l)) (hl : ¬Listed f s l L) :
    2 ≤ n ∧ l = 0 ∧ (n = 3 → 0 < s) ∧ L = even f := by
  unfold Listed at hl
  push Not at hl
  have hn : 2 ≤ n := by have := h.rank;omega
  by_cases he : 0 < l
  · rw [base,if_pos he] at c
    exact (hl.2.2 (d.no_half_C hn (d.doubled he) c)).elim
  rw [base,if_neg he] at c
  have h₀ := (le_of_not_gt he).antisymm d.long
  have hd (ht : n = 3) : 0 < s :=
    lt_of_le_of_ne d.short (fun hs => hl.2.1 ht hs.symm h₀)
  refine ⟨hn,h₀,hd,Or.resolve_right ?_ hl.2.2⟩
  by_cases h4 : 4 ≤ n
  · exact d.no_half_D h4 c
  apply integral_options d.lo
  exact d.single (by
    by_cases ht : n = 3
    · exact hd ht
    exact (h.small (by omega)).resolve_right he)

def Edge (f : Fin (n+1) → V) (R : ι → Factor V) (G : ℝ → V → ℝ) (s m : ℝ) :=
  Face.LocalModel R G (point f 1 2) (direction f 1 2) ∧
  (n = 2 → s = 2*m → InteriorCorrection R G)

lemma two (h : 2 ≤ n) :
    (1 : Fin (n+1)) ≠ 0 ∧ (2 : Fin (n+1)) ≠ 0 ∧ (1 : Fin (n+1)) ≠ 2 := by
  have h1 : (1 : Fin (n+1)).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < n+1 by omega)
  have h2 : (2 : Fin (n+1)).val = 2 :=
    Nat.mod_eq_of_lt (show 2 < n+1 by omega)
  simp only [ne_eq,← Fin.val_inj,h1,h2,Fin.val_zero]
  decide

omit [DiscreteTopology L] in
theorem Data.early (d : Data r s 0 m f R L) (h : Range n s 0 m)
    (hn : 2 ≤ n) (hd : n = 3 → 0 < s) (hs : Simple R) (hc : Edge f R G s m) :
    Early G (point f 1 2) (direction f 1 2) := by
  obtain ⟨hi,hj,he⟩ := two hn
  by_cases hz : ampSlope R (point f 1 2) (direction f 1 2) = 0
  · obtain ⟨rfl,ha⟩ := d.cancellation hn hd hi hj he hz
    obtain rfl := h.B3 rfl rfl ha
    simp only [mul_one] at ha
    subst s
    exact d.grassmannian hs hc.1 (hc.2 rfl (by ring))
  exact hc.1.first hz

theorem Data.finite (d : Data r s l m f R L) (h : Range n s l m)
    (c : CentralTests R L (base f l)) (hl : ¬Listed f s l L)
    (hk : RegularKernel L G) (hs : Simple R)
    (hm : l = 0 → L = even f → ¬Listed f s l L → Edge f R G s m) :
    (good L G).Finite := by
  obtain ⟨hn,rfl,hd,rfl⟩ := d.alternative h c hl
  obtain ⟨hi,hj,he⟩ := two hn
  exact (d.foot hi hj he).finite hk (d.early h hn hd hs (hm rfl rfl hl))
end
end PolarHeat.ClassicalType
