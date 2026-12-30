/-
Complementary levels are conjugate, so the middle elementary wave is real.
-/
import PolarHeat.ElementaryWaves
import PolarHeat.NegativeOrbit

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

lemma Frame.complementary (h : Frame r e) (s : Finset (Fin n)) :
    omega r e sᶜ = -omega r e s := by simp [omega,rescale,h.complement]

theorem Frame.conjugate (h : Frame r e) (hd : d ≤ n) (x : V) :
    star (elementary r e d x) = elementary r e (n-d) x := by
  simp only [elementary,← exponential_omega,Complex.star_def,map_sum]
  refine sum_bij (fun (s : Finset (Fin n)) _ => sᶜ) ?_ (fun _ _ _ _ he => compl_injective he) ?_ ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hs).2]⟩
  · intro t ht
    refine ⟨tᶜ,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,compl_compl t⟩
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp ht).2]
    omega
  intro s _
  rw [h.complementary,← exp_star]
  rfl

theorem Frame.middle (h : Frame r e) (hd : 2*d = n) (x : V) :
    (elementary r e d x).im = 0 := by
  have he := h.conjugate (d := d) (by omega) x
  rw [show n-d=d by omega] at he
  have hh := congrArg Complex.im he
  rw [Complex.star_def,Complex.conj_im] at hh
  linarith

end
end PolarHeat.TypeA
