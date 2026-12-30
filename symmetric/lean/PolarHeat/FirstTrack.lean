/-
The first elementary sum and its squared norm on the common edge.
-/
import PolarHeat.CyclicPhases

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
namespace Frame
variable (h : Frame r e)
include h

lemma one_track (i j) (u : ℝ) : elementary r e 1 (track e i j u) =
    ((n:ℂ)-1) * cis u + cis ((1-n:ℝ)*u) := by
  rw [elementary_one]
  change ∑ k, phase r e (track e i j u) k = _
  have hn : 1 ≤ n := by have := h.rank;omega
  simp only [h.phase_track]
  rw [← add_sum_erase univ _ (mem_univ j),if_pos rfl]
  rw [sum_congr rfl (g := fun _ => cis u)
    (fun k hk => by rw [if_neg (mem_erase.mp hk).1]),sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one,add_comm]

lemma norm_track (i j) (u : ℝ) : ‖elementary r e 1 (track e i j u)‖^2 =
    ((n:ℝ)-1)^2+1+2*(n-1:ℝ)*cos (2*π*n*u) := by
  rw [h.one_track,Complex.sq_norm,Complex.normSq_add,map_mul,cis_sq,cis_sq,mul_one,mul_assoc]
  have he : cis u * starRingEnd ℂ (cis ((1-n:ℝ)*u)) = cis (n*u) :=
    (cis_sub _ _).trans (by congr 1;ring)
  rw [he,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.normSq_ofReal,Complex.re_ofReal_mul,cis_real]
  ring_nf

end Frame
end
end PolarHeat.TypeA
