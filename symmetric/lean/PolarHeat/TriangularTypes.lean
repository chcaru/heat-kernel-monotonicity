/-
Rank two. The long roots give A2 and adding all short roots gives G2.
Use centrality to derive every permitted period lattice.
-/
import PolarHeat.HexPeriods
import PolarHeat.SignedSupport

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V} {r s l m : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {u v A B : V}


structure Triangular (r s l : ℝ) (u v : V) (R : ι → Factor V) : Prop extends HexFrame r u v where
  span : space ![u,v] = ⊤
  short : 0 ≤ s
  long : 0 < l
  rows : ∀ g : V → ℝ, Function.Even g →
    mass R g = s * shortHex (rescale r u) (rescale (3*r) v) g +
      l * longHex (rescale r u) (rescale (3*r) v) g

namespace Triangular
variable (h : Triangular r s l u v R)
include h

open RootTest

lemma check (hs : Simple R) {P : V → Prop} (hp : RootTest P) (ht : ∀ i, P (R i).a) :
    P ((2:ℝ) • rescale r u) ∧ P (rescale r u-(3:ℝ) • rescale (3*r) v) ∧
      P (rescale r u+(3:ℝ) • rescale (3*r) v) ∧ (0 < s → P (rescale r u-rescale (3*r) v)) := by
  have he := (RootTest.check hs _).mp ht
  have hnn (x y : V) : 0 ≤ pair (miss P) x y := add_nonneg (ge _ _) (ge _ _)
  rw [h.rows _ hp.even,shortHex,longHex,add_eq_zero_iff_of_nonneg
    (mul_nonneg h.short (add_nonneg (ge _ _) (hnn _ _)))
    (mul_nonneg h.long.le (add_nonneg (ge _ _) (hnn _ _))),
    ClassicalType.times_zero h.short,ClassicalType.times_zero h.long.le] at he
  have hh := he.2 h.long
  rw [add_eq_zero_iff_of_nonneg (ge _ _) (hnn _ _),zero_iff,pairs] at hh
  refine ⟨hh.1,hh.2.1,hh.2.2,fun ht => ?_⟩
  have hu := he.1 ht
  rw [add_eq_zero_iff_of_nonneg (ge _ _) (hnn _ _),pairs] at hu
  exact hu.2.1

lemma lower (p : CentralForm R L) : hex u v ≤ L := by
  obtain ⟨ha,_,hb,-⟩ := h.check p.toSimple (test_span L) (coroot_le.mp p.lower)
  have hv : (3:ℝ) • rescale (3*r) v = rescale r v := by unfold rescale;module
  have hq : ‖u + v‖^2 = 4*r := by rw [norm_add_sq_real,h.first,h.last,h.ortho];ring
  have hh : rescale r u + (3:ℝ) • rescale (3*r) v = rescale r (u+v) := by
    rw [hv,rescale,rescale,rescale,smul_add]
  simp only [hh,dual_scaled h.pos (by norm_num : (0:ℝ)<4) hq,
    show (2/4:ℝ) = 1/2 by norm_num] at hb
  simp only [dual_double h.pos h.first] at ha
  apply Submodule.span_le.mpr
  rintro _ (rfl|he)
  · exact ha
  rwa [Set.mem_singleton_iff.mp he]

lemma rotate (hz : s = 0) : PositiveForm R (hex (thirdAxis v) u) := by
  have hr := h.pos
  have he : HexFrame (r/3) (thirdAxis v) u := by
    refine ⟨by positivity,?_,by rw [h.first]; ring,?_⟩
    · rw [thirdAxis,norm_smul,mul_pow,h.last,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
      ring
    rw [real_inner_comm,thirdAxis,real_inner_smul_right,h.ortho,mul_zero]
  have hs : space ![thirdAxis v,u] = ⊤ := by
    apply top_unique
    rw [← h.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact space_mem _ (1 : Fin 2)
    have hm : thirdAxis v ∈ space ![thirdAxis v,u] := space_mem _ 0
    convert! (space ![thirdAxis v,u]).smul_mem (3:ℝ) hm using 1
    simp [thirdAxis,smul_smul]
  refine PositiveForm.triangle _ _ _ he hs ⟨l,0,h.long.le,le_rfl,?_⟩
  intro g hg
  have hb : rescale (r/3) (thirdAxis v) = (3:ℝ) • rescale (3*r) v := by
    unfold rescale thirdAxis;module
  rw [h.rows _ hg,hz,zero_mul,zero_add,zero_mul,add_zero,shortHex,longHex,hb,
    show (3:ℝ)*(r/3)=r by ring,pair_swap hg]

theorem positive_form (p : CentralForm R L) : PositiveForm R L := by
  have hl := h.lower p
  obtain ⟨ha,hb,_,hc⟩ := h.check p.toSimple (test_upper L) p.upper
  by_cases hu : L ≤ hex u v
  · rw [le_antisymm hu hl]
    exact PositiveForm.triangle _ _ _ h.toHexFrame h.span ⟨s,l,h.short,h.long.le,h.rows⟩
  have ht := hex_upper h.toHexFrame h.span ha hb
  have hm : (3:ℤ) • thirdAxis v ∈ hex u v := by
    obtain ⟨hx,hy⟩ := in_hex u v
    convert! (hex u v).sub_mem ((hex u v).add_mem hy hy) hx using 1
    rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat,thirdAxis]
    module
  rw [hex_saturation] at ht
  rw [saturated_or_equal hl hm ht hu,← hex_saturation]
  exact h.rotate ((le_of_not_gt fun h0 => hu (hex_small h.toHexFrame h.span ha (hc h0))).antisymm
    h.short)

end Triangular
end
end PolarHeat
