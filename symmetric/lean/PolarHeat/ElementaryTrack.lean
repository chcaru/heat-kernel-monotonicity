/-
Real elementary polynomials of degrees one and two on the common edge.
-/
import PolarHeat.FirstTrack
import PolarHeat.PairPhases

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

lemma one_real (i j) (u : ℝ) : (elementary r e 1 (track e i j u)).re =
    ((n:ℝ)-1) * cos (2*π*u) + cos (2*π*((1-n:ℝ)*u)) := by
  rw [h.one_track,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.add_re,Complex.re_ofReal_mul,cis_real,cis_real]

lemma two_real (i j) (u : ℝ) : (elementary r e 2 (track e i j u)).re =
    ((n:ℝ)-1)*(n-2)/2*cos (4*π*u) + (n-1:ℝ)*cos (2*π*((2-n:ℝ)*u)) := by
  rw [elementary,Complex.re_sum]
  have he (s) (hs : s ∈ powersetCard 2 (univ : Finset (Fin n))) :
      (∏ k ∈ s, phase r e (track e i j u) k).re =
        if j ∈ s then cos (2*π*((2-n:ℝ)*u)) else cos (4*π*u) := by
    rw [h.pair_phase i j u (mem_powersetCard.mp hs).2]
    split <;> rw [cis_real]
    ring_nf
  obtain ⟨ha,hb⟩ := pair_count h.rank j
  rw [sum_congr rfl he,sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ha,hb,add_comm]

end Frame
end
end PolarHeat.TypeA
