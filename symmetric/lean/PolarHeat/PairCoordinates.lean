/-
Pair sectors have integral physical coordinates and no individual odd translation.
-/
import PolarHeat.SectorPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

lemma Periods.integral_part (p : Periods R L Q) (i : ι) (hz : z ∈ L) :
    ∃ n : ℤ, part R z i = n • axis R i := by
  obtain ⟨n,hn⟩ := p.integral _ hz i
  exact ⟨n,by rw [part,hn,Int.cast_smul_eq_zsmul]⟩

lemma Lock.parts (h : Lock R L i j) (p : Periods R L Q)
    (hz : z ∈ block R i ⊔ block R j) :
    z = part R z i + part R z j := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have hu' : part R u i = u := by
    obtain ⟨b,rfl⟩ := h.left.block_mem hu
    rw [part,axis,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul,mul_assoc,
      mul_inv_cancel₀ (p.pos_sq _).ne',mul_one]
  have hv' : part R v j = v := by
    obtain ⟨b,rfl⟩ := h.right.block_mem hv
    rw [part,axis,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul,mul_assoc,
      mul_inv_cancel₀ (p.pos_sq _).ne',mul_one]
  have hn : ¬ linked R i j := fun e => h.ne ((h.left.only e).mp rfl)
  have h₁ := block_orthogonal hn (linked.refl R i).mem hv
  have h₂ := block_orthogonal (fun e : linked R j i => hn e.rev) (linked.refl R j).mem hu
  rw [part_add,part_add,hu',hv',part,part,h₁,h₂,zero_smul,zero_smul,zero_add,add_zero]

omit [InnerProductSpace ℝ V] in
lemma period_even {n : ℤ} (h₂ : (2:ℤ) • z ∈ L) (h₁ : z ∉ L) (hn : n • z ∈ L) :
    ∃ r : ℤ, n = 2*r := by
  by_cases he : n = 2 * (n / 2)
  · exact ⟨_,he⟩
  have e : n = 2*(n/2)+1 := by omega
  exfalso
  apply h₁
  have h := L.sub_mem hn (L.smul_mem (n/2) h₂)
  rwa [smul_smul,← sub_smul,show n - n/2*2 = 1 by omega,one_smul] at h
end
end PolarHeat.Deck
