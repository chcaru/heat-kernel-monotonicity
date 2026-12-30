/-
Compensated permutations fix the edge and tie all the transverse derivatives.
-/
import PolarHeat.CyclicEdge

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

lemma fixed_track {T : V ≃ₗᵢ[ℝ] V} {σ : Equiv.Perm (Fin n)}
    (he : ∀ l, T (e l) = e (σ l)) (hj : σ j = j) (i) (u : ℝ) :
    T (track e i j u) + (e (σ i)-e i) = track e i j u := by
  simp only [track,map_sub,map_neg,map_smul,he,hj]
  abel

lemma Frame.tied_deriv (h : Frame r e) (lo : coroots e ≤ L)
    {f : V → ℝ} (hp : Periodic L f)
    (hs : ∀ a b : Fin n, ∀ v, f (Harmonic.reflect (root r e a b) v) = f v)
    (i j : Fin n) (u : ℝ) (hf : DifferentiableAt ℝ f (track e i j u))
    {k l : Fin n} (hk : k ≠ j) (hl : l ≠ j) :
    fderiv ℝ f (track e i j u) (e k) = fderiv ℝ f (track e i j u) (e l) := by
  by_cases he : k = l
  · rw [he]
  let T := Harmonic.reflect (root r e k l)
  let σ := Equiv.swap k l
  have hb : σ j = j := Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm
  have ht : ∀ v, T (e v) = e (σ v) := h.swap he
  have ha (t : ℝ) : f (track e i j u + t • e k) = f (track e i j u + t • e l) := by
    rw [← hs k l,← hp _ _ (lo ((coroots e).neg_mem (coroot e (σ i) i))),sub_neg_eq_add]
    change f (T _ + _) = _
    rw [map_add,add_right_comm,fixed_track ht hb,map_smul,ht,show σ k = l from Equiv.swap_apply_left _ _]
  have hd := fixed_line hf (e k)
  simp_rw [ha] at hd
  exact hd.unique (fixed_line hf _)

end
end PolarHeat.TypeA
