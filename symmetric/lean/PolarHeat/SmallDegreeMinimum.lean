/-
Identification of the whole first frequency set for the small-degree rows.
-/
import PolarHeat.CyclicComparison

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

def Singles (r : ℝ) (e : Fin n → V) (d : ℕ) (x : V) :=
  ∃ s : Finset (Fin n), s.card = d ∧ (x = omega r e s ∨ x = -omega r e s)

lemma sign_integral (hx : integerOn L x) : integerOn L (-x) := by
  intro z hz
  obtain ⟨u,hu⟩ := hx z hz
  exact ⟨-u,by rw [inner_neg_left,hu,Int.cast_neg]⟩

namespace Weights
variable (h : Weights r m e R)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

lemma one_info (hs : SmallDegree n (index e L)) (hx : Singles r e (index e L) x) :
    integerOn L x ∧ x ≠ 0 ∧ energy R x = single n r m (index e L) := by
  obtain ⟨s,hc,he⟩ := hx
  obtain ⟨hp,hn⟩ := hs.shift h.rank
  have hv := (h.frequency lo hi (s := s)).mpr (dvd_of_eq hc.symm)
  have h₀ := h.omega_ne (s := s) (by omega) (by omega)
  have h₁ := h.cost s
  rw [hc] at h₁
  rcases he with rfl|rfl
  · exact ⟨hv,h₀,h₁⟩
  exact ⟨sign_integral hv,neg_ne_zero.mpr h₀,(h.signed _).trans h₁⟩

theorem low (hs : SmallDegree n (index e L)) (hx : integerOn L x) (hn : x ≠ 0) :
    single n r m (index e L) ≤ energy R x ∧
      (energy R x = single n r m (index e L) → Singles r e (index e L) x) := by
  rcases h.alternatives (fun _ hz => hx _ (lo hz)) hn with ⟨s,hp,hu,rfl⟩|⟨hl,_⟩
  · rw [h.cost]
    obtain ⟨hb,he⟩ := best_single h.pos h.mult hp hu (h.index_dvd lo hi) ((h.frequency lo hi).mp hx)
    refine ⟨hb,fun hh => ?_⟩
    rcases he.mp hh with hh|hh
    · exact ⟨s,hh,.inl rfl⟩
    refine ⟨sᶜ,by rw [card_compl,Fintype.card_fin];omega,.inr ?_⟩
    simp [omega,h.complement,rescale]
  have hh := (hs.less h.rank h.pos h.mult).trans_le hl
  exact ⟨hh.le,fun hw => (hh.ne' hw).elim⟩

end Weights
end
end PolarHeat.TypeA
