/-
Integral coordinates of the coroot and coweight lattices of A2.
The latter is another triangular lattice rotated and rescaled.
-/
import PolarHeat.PositiveForms
import PolarHeat.RootLattices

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


lemma in_hex (u v : V) :
    u ∈ hex u v ∧ (1/2:ℝ) • (u+v) ∈ hex u v :=
  ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩

def thirdAxis (v : V) := (1/3:ℝ) • v

lemma hex_saturation (u v : V) :
    hex (thirdAxis v) u = hex u v ⊔ Submodule.span ℤ {thirdAxis v} := by
  have he : (1/2:ℝ) • (thirdAxis v + u) = (1/2:ℝ) • (u+v) - thirdAxis v := by
    unfold thirdAxis;module
  have h₁ := in_hex u v
  have h₂ := in_hex (thirdAxis v) u
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (rfl|hy)
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    obtain rfl := Set.mem_singleton_iff.mp hy
    rw [he]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h₁.2)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  refine sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₂.1))
  rintro _ (rfl|hy)
  · convert! (hex (thirdAxis v) _).sub_mem ((hex (thirdAxis v) _).add_mem h₂.2 h₂.2) h₂.1 using 1
    module
  obtain rfl := Set.mem_singleton_iff.mp hy
  convert! (hex (thirdAxis v) _).add_mem h₂.2 h₂.1 using 1
  rw [he,sub_add_cancel]

omit [InnerProductSpace ℝ V] in
lemma saturated_or_equal {z : V} (h : Q ≤ L) (h3 : (3:ℤ) • z ∈ Q)
    (hu : L ≤ Q ⊔ Submodule.span ℤ {z}) (hne : ¬L ≤ Q) :
    L = Q ⊔ Submodule.span ℤ {z} := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (show ¬(L : Set V) ⊆ Q from hne)
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp (hu hx)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hm : a • z ∈ L := by simpa using L.sub_mem hx (h hy)
  have hq := Q.smul_mem (a/3) h3
  rw [← mul_smul] at hq
  by_cases e : a = a/3*3
  · exact (hn (Q.add_mem hy (by rwa [← e] at hq))).elim
  refine le_antisymm hu (sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  have hf := L.sub_mem hm (h hq)
  rw [← sub_smul] at hf
  rcases (show a-a/3*3 = 1 ∨ a-a/3*3 = 2 by omega) with e'|e'
  · simpa [e'] using hf
  rw [e'] at hf
  have ht := L.sub_mem (h h3) hf
  rw [← sub_smul,show (3:ℤ)-2 = 1 by decide,one_smul] at ht
  exact ht

lemma hex_coordinates (h : HexFrame r u v) (hs : space ![u,v] = ⊤) (z : V) :
    z = ⟪rescale r u,z⟫ • u + ⟪rescale (3*r) v,z⟫ • v := by
  have hz : z ∈ space ![u,v] := by rw [hs];trivial
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  suffices ∀ w, ⟪z - (⟪rescale r u,z⟫ • u + ⟪rescale (3*r) v,z⟫ • v),w⟫ = 0 from this _
  intro w
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,h.frame.form hz]
  simp [Fin.sum_univ_two,h.first,h.last,rescale,real_inner_smul_left,div_eq_inv_mul]

lemma hex_upper (h : HexFrame r u v) (hs : space ![u,v] = ⊤)
    (hd : integerOn L ((2:ℝ) • rescale r u))
    (he : integerOn L (rescale r u-(3:ℝ) • rescale (3*r) v)) :
    L ≤ hex (thirdAxis v) u := by
  rw [hex_saturation]
  intro z hz
  obtain ⟨a,ha⟩ := hd z hz
  obtain ⟨b,hb⟩ := he z hz
  rw [real_inner_smul_left] at ha
  rw [inner_sub_left,real_inner_smul_left] at hb
  refine Submodule.mem_sup.mpr
    ⟨_,(hex u v).smul_mem a (in_hex u v).2,_,
      (Submodule.span ℤ {thirdAxis v}).smul_mem (-(a+b)) (Submodule.subset_span rfl),?_⟩
  apply Eq.trans _ (hex_coordinates h hs z).symm
  rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,Int.cast_neg,Int.cast_add,← ha,← hb]
  unfold thirdAxis
  module

lemma hex_small (h : HexFrame r u v) (hs : space ![u,v] = ⊤)
    (hd : integerOn L ((2:ℝ) • rescale r u))
    (he : integerOn L (rescale r u-rescale (3*r) v)) :
    L ≤ hex u v := by
  intro z hz
  obtain ⟨a,ha⟩ := hd z hz
  obtain ⟨b,hb⟩ := he z hz
  rw [real_inner_smul_left] at ha
  rw [inner_sub_left] at hb
  have ht := (hex u v).add_mem ((hex u v).smul_mem b (in_hex u v).1)
    ((hex u v).smul_mem (a-2*b) (in_hex u v).2)
  convert! ht using 1
  apply Eq.trans (hex_coordinates h hs z)
  rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,← ha,← hb]
  module
end
end PolarHeat
