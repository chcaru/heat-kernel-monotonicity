/-
Use the certified integral orbit of the first weight. Nodes are actual vectors and opposite nodes are distinct.
-/
import PolarHeat.SevenDiagram
import PolarHeat.ExceptionalSet

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open scoped Classical

def roots (a : Fin 7 → V) := support a 0

def label (a : Fin 7 → V) (l : Row 7) := (1/2:ℝ) • combine a l

def nodes (a : Fin 7 → V) : Set V := label a '' {l | l ∈ E7.waves}

abbrev Node (a : Fin 7 → V) := ↥(nodes a)
abbrev Positive := {l : Row 7 // l ∈ E7.roots}

instance nodeFinite (a : Fin 7 → V) : Fintype (Node a) :=
  ((List.finite_toSet _).image (label a)).fintype

instance posFinite : Fintype Positive := (List.finite_toSet _).fintype

def base (a : Fin 7 → V) := weights E7 a E7.first

lemma base_eq (a : Fin 7 → V) : base a = label a (E7.M E7.first) := by
  have e : (E7.δ:ℝ) = 2 := by exact_mod_cast (by decide : E7.δ = 2)
  rw [base,weights,label,e,one_div]

lemma base_mem (a : Fin 7 → V) : base a ∈ nodes a :=
  ⟨_,orbits7.first.contains,(base_eq a).symm⟩

lemma node_iff : x ∈ nodes a ↔ ∃ l, Reach (E7.M E7.first) l ∧ label a l = x := by
  simp only [nodes,Set.mem_image,Set.mem_setOf,orbits7.first.iff]

lemma node_card (g : Diagram 1 a) : Fintype.card (Node a) = 56 := by
  let f : {l : Row 7 // l ∈ E7.waves} → Node a :=
    fun l => ⟨_,l.val,l.property,rfl⟩
  have e : Function.Bijective f := by
    constructor
    · intro l m h
      have he : label a l.val = label a m.val := congrArg Subtype.val h
      have hf := smul_right_injective V (by norm_num : (1/2:ℝ) ≠ 0) he
      apply Subtype.ext
      apply (g.frame checked7 orbits7).injective
      simp [axisVec,hf]
    rintro ⟨x,l,h,rfl⟩
    exact ⟨⟨l,h⟩,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f e)]
  let u : {l : Row 7 // l ∈ E7.waves} ≃ ↥(E7.waves.toFinset) :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.card_congr u,Fintype.card_coe,List.toFinset_card_of_nodup orbits7.first.once]
  exact Diagram.counts.2.1

end
end PolarHeat.Seven
