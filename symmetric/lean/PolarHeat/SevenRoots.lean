/-
Root lengths, both signs, the simple axes and the lattice inclusion.
-/
import PolarHeat.SevenWalk

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

lemma roots_eq (a : Fin 7 → V) : roots a = signed a E7.roots := orbits7.support_eq _ _

lemma root_simple (a : Fin 7 → V) (i : Fin 7) : a i ∈ roots a := by
  rw [roots_eq]
  exact ⟨_,orbits7.simple i,.inl (vertex_value a i).symm⟩

lemma root_lattice (hx : x ∈ roots a) : x ∈ lattice a := by
  obtain ⟨l,_,rfl⟩ := hx
  exact combine_mem a l

lemma root_neg (hx : x ∈ roots a) : -x ∈ roots a := by
  rw [roots_eq] at hx ⊢
  rcases hx with ⟨l,hl,rfl|rfl⟩
  · exact ⟨_,hl,.inr rfl⟩
  exact ⟨_,hl,.inl (neg_neg _)⟩

lemma root_size (g : Diagram 1 a) (hx : x ∈ roots a) : ‖x‖^2 = 2 := by
  simpa only [mul_one] using g.size (o := 0) hx

lemma root_ne (g : Diagram 1 a) (hx : x ∈ roots a) : x ≠ 0 := by
  intro e
  have h := root_size g hx
  rw [e,norm_zero] at h
  norm_num at h

lemma root_add (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a) (e : ⟪x,y⟫ = -1) :
    x+y ∈ roots a := by
  obtain ⟨b,hb,hr⟩ := g.reflection_closed (o := 0) hx y hy
  rw [mul_one] at hb
  rwa [← hb,e,neg_smul,one_smul,sub_neg_eq_add,add_comm] at hr

end
end PolarHeat.Seven
