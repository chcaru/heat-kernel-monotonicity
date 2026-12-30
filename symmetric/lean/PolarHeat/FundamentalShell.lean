/-
Opposite shells coincide exactly in the middle degree. Otherwise they are disjoint.
-/
import PolarHeat.MiddleWaves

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

def shell (r : ℝ) (e : Fin n → V) (d : ℕ) : Finset V := by
  classical
  exact (powersetCard d (univ : Finset (Fin n))).image (omega r e)

lemma mem_shell : x ∈ shell r e d ↔ ∃ s : Finset (Fin n), s.card = d ∧ omega r e s = x := by
  classical
  simp [shell]

namespace Frame
variable (h : Frame r e)
include h

lemma middle_iff (hd : 0 < d) (hw : 2*d ≤ n) (hx : x ∈ shell r e d) :
    -x ∈ shell r e d ↔ 2*d = n := by
  obtain ⟨s,hc,rfl⟩ := mem_shell.mp hx
  refine ⟨fun ht => ?_,fun he => mem_shell.mpr ⟨sᶜ,?_,h.complementary _⟩⟩
  · obtain ⟨t,ht,he⟩ := mem_shell.mp ht
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have hx := congrArg (fun y => projection e y i) he
    have ha : projection e (-omega r e s) i = -projection e (omega r e s) i := inner_neg_right ..
    simp only [h.omega_coord,ha,if_pos hi,hc,ht] at hx
    have := h.size
    have h₁ : 2*(d:ℝ) ≤ n := by exact_mod_cast hw
    split at hx <;> field_simp at hx
    · linarith
    exact_mod_cast (show 2*(d:ℝ) = n by linarith)
  rw [card_compl,Fintype.card_fin,hc]
  omega

lemma shell_sum (d : ℕ) (x : V) :
    ∑ u ∈ shell r e d, Harmonic.wave u x = (elementary r e d x).re := by
  classical
  unfold shell
  rw [sum_image,elementary_real]
  intro s hs t ht he
  exact h.set_injective ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp ht).2.symm) he

end Frame
end
end PolarHeat.TypeA
