/-
Equal Fourier coefficients for the fundamental weights indexed by subsets of equal size.
-/
import PolarHeat.SimplexReflections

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

variable {A : Packet V} (h : Frame r e)
    (p : ∀ i j, A.Symmetry (Harmonic.reflect (root r e i j)))
include h p

lemma Frame.permuting (σ : Equiv.Perm (Fin n)) :
    ∃ T : V ≃ₗᵢ[ℝ] V, A.Symmetry T ∧ ∀ i, T (e i) = e (σ i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨LinearIsometryEquiv.refl _ _,fun _ => rfl, fun _ => rfl⟩
  | swap_mul σ i j hne ih =>
    obtain ⟨T,ht,he⟩ := ih
    refine ⟨(Harmonic.reflect (root r e i j)) * T,fun x => ?_,fun k => ?_⟩
    · exact ((p i j) (T x)).trans (ht x)
    change Harmonic.reflect _ (T (e k)) = _
    rw [he,h.swap hne]
    rfl

lemma Frame.same_size {t : Finset (Fin n)} (hc : s.card = t.card) :
    A.c (omega r e s) = A.c (omega r e t) := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t hc
  obtain ⟨T,ht,he⟩ := h.permuting p σ
  rw [← A.reflect ht (omega r e s)]
  simp [omega,rescale,vertex,map_sum,he,sum_map]

end
end PolarHeat.TypeA
