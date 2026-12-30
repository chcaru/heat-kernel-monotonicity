/-
A positive multiple of the doubled-axis polynomial plus at most mixed and constant terms.
-/
import PolarHeat.RankFourBands

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (half f)] [IsZLattice ℝ (half f)]
variable (h : Family r 0 l m f R) (hl : 0 < l) (law : Law (half f) R D)
include h hl law

theorem second_band :
    ∃ a b c : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ x,
      D.layer (rate (doubled 3 r 0 l m)) x =
        (c + a*axesSum r f 2 x) + b*mixedSum r f x := by
  let e := doubled 3 r 0 l m
  obtain ⟨A,hA,hp⟩ := law.packet e
  obtain ⟨hi,_,he⟩ := second_witness h.dispersion 0
  obtain ⟨v,hv,hv'⟩ := law.has_frequency hi he hA hp
  have ht (x) (hx : x ∈ A.S) (hn : x ≠ 0) :=
    second_candidates h.dispersion hl (A.integrality hA.periodic hx) hn (hA.bound law.form hx)
  have hz : v ≠ 0 := by
    have hg : 0 < e := (h.dispersion.mid_attained h.rank).positive.trans h.dispersion.cheaper
    intro e'
    rw [e'] at hv'
    have he : energy R (0:V) = 0 := by simp [energy]
    exact hg.ne' (hv'.symm.trans he)
  let B := A.part R (· = e)
  let C := A.part R (fun u => ¬u = e)
  have hb : activePacket B := ⟨v,(A.part_mem).mpr ⟨hv,hv'⟩,hz⟩
  have hs (P : ℝ → Prop) := h.paired law.form.toSimple (A.part_symmetric law.weyl hA.symmetric P)
  have hu : supportedAway B (fun x => ∃ i, x = dbl r f i ∨ x = -dbl r f i) := by
    intro x hx hn
    obtain ⟨hx,hw⟩ := A.part_mem.mp hx
    apply h.dbl_of
    exact ((ht x hx hn).resolve_left fun hu =>
      h.dispersion.cheaper.ne (hu.1.symm.trans hw)).2
  obtain ⟨a,ha,hb'⟩ := h.axial (b := 2) two_ne_zero hb (hs _) hu
  have hc : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, C.poly x = C.c 0 + b*mixedSum r f x := by
    by_cases hw : activePacket C
    · have hu : supportedAway C (Middle f) := by
        intro x hx hn
        obtain ⟨hx,hr⟩ := A.part_mem.mp hx
        exact ((ht x hx hn).resolve_right fun ht => hr ht.1).2
      obtain ⟨b,hb,hf⟩ := h.mixed_packet (by decide) hw (hs _) hu
      exact ⟨b,hb.le,hf⟩
    refine ⟨0,le_rfl,fun x => ?_⟩
    rw [zero_mul,add_zero,Packet.poly,Packet.weight]
    rw [sum_eq_single 0]
    · simp [Harmonic.wave]
    · exact fun u hu hn => (hw ⟨u,hu,hn⟩).elim
    intro h₀
    rw [C.outside 0 h₀,zero_mul]
  obtain ⟨b,hb,hh⟩ := hc
  refine ⟨a,b,B.c 0+C.c 0,ha,hb,fun x => ?_⟩
  rw [← hp,A.part_poly R (· = e)]
  change B.poly x + C.poly x = _
  rw [hb',hh]
  ring

end Full

end
end PolarHeat.ClassicalType
