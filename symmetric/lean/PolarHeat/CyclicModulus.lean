/-
The class of every simplex vertex is a generator of exact order n.
-/
import PolarHeat.EvenA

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

omit [InnerProductSpace ℝ V] in
lemma vertex_class (e : Fin n → V) (i : Fin n) (s : Finset (Fin n)) :
    (s.card:ℤ) • e i - vertex e s ∈ coroots e := by
  rw [vertex,natCast_zsmul,← sum_const,← sum_sub_distrib]
  exact Submodule.sum_mem _ fun j _ => coroot _ _ _

namespace Frame
variable (h : Frame r e)
include h

theorem modulus (l : ℤ) (i : Fin n) :
    l • e i ∈ coroots e ↔ (n:ℤ) ∣ l := by
  have hn := h.size
  constructor
  · intro he
    obtain ⟨z,hz⟩ := h.q_int he i
    rw [atIndex,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right] at hz
    change (l:ℝ) * atIndex r e (e i) i = z at hz
    rw [h.gram,if_pos rfl] at hz
    refine ⟨l-z,?_⟩
    have ht : (l:ℝ) = n * ((l:ℝ) - z) := by field_simp at hz; nlinarith
    exact_mod_cast ht
  · rintro ⟨a,rfl⟩
    have ha := vertex_class e i univ
    rw [h.all,sub_zero,card_univ,Fintype.card_fin] at ha
    rw [mul_comm,mul_smul]
    exact (coroots e).smul_mem a ha

end Frame
end
end PolarHeat.TypeA
