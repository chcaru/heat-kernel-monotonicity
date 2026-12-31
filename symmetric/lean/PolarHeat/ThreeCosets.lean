/-
An explicit three-element quotient from one extra generator of order three.
-/
import PolarHeat.HexPeriods

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

omit [InnerProductSpace ℝ V] in
lemma triple_multiple (h : (3:ℤ) • z ∈ S) (hz : z ∉ S) (a : ℤ) :
    a • z ∈ S ↔ 3 ∣ a := by
  have hq := S.smul_mem (a/3) h
  rw [← mul_smul] at hq
  refine ⟨fun ha => ?_,?_⟩
  · by_contra hn
    have ht := S.sub_mem ha hq
    rw [← sub_smul] at ht
    rcases (show a-a/3*3 = 1 ∨ a-a/3*3 = 2 by omega) with e|e
    · rw [e,one_smul] at ht
      exact hz ht
    rw [e] at ht
    have hd := S.sub_mem h ht
    rw [← sub_smul,show (3:ℤ)-2 = 1 by decide,one_smul] at hd
    exact hz hd
  intro hd
  rwa [show a/3*3 = a by omega] at hq

omit [InnerProductSpace ℝ V] in
lemma triple_card (e : L = S ⊔ Submodule.span ℤ {z}) (h : (3:ℤ) • z ∈ S) (hz : z ∉ S) :
    Nat.card (L ⧸ S.comap L.subtype) = 3 := by
  let A := S.comap L.subtype
  let b : L := ⟨z,by rw [e];exact Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
  let f : Fin 3 → L ⧸ A := fun i => Submodule.Quotient.mk ((i.val:ℤ) • b)
  have hi : Function.Injective f := by
    intro i j hij
    have ht := (Submodule.Quotient.eq A).mp hij
    rw [← sub_smul] at ht
    have := (triple_multiple h hz ((i.val:ℤ)-j.val)).mp ht
    omega
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective A y
    have ha := (le_of_eq e) a.property
    obtain ⟨u,hu,w,hw,hew⟩ := Submodule.mem_sup.mp ha
    obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hw
    let i : Fin 3 := ⟨(n%3).toNat,by omega⟩
    refine ⟨i,(Submodule.Quotient.eq A).mpr ?_⟩
    change (i.val:ℤ) • z - (a:V) ∈ S
    rw [← hew,add_comm,← sub_sub,← sub_smul]
    exact S.sub_mem ((triple_multiple h hz _).mpr (by dsimp [i]; omega)) hu
  simpa using Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm
end
end PolarHeat.Enlarged
