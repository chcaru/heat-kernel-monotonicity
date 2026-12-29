/-
Pass from the mass specification of a scaled root system to its pointwise and ordinary directional data.
-/
import PolarHeat.TransportPotential

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


def Inside (r : ℝ) (f : Fin 3 → V) (x : V) :=
  Interior (entry r f x 0) (entry r f x 1) (entry r f x 2)

variable (h : Data (n := 2) r 2 0 1 f R L)
include h

lemma Data.generic (hs : Simple R) (hx : Inside r f x) : Generic R x := by
  classical
  let u : V → ℝ := fun a => if active ⟪a,x⟫ then 0 else 1
  have hv : Function.Even u := by
    intro a
    simp only [u,inner_neg_left,active,abs_neg]
    split_ifs <;> rfl
  have hr (i : Fin 3) : ⟪rescale r (f i),x⟫ = entry r f x i := rfl
  have he : mass R u = 0 := by
    rw [h.three_mass _ hv]
    simp only [u,pair,inner_sub_left,inner_add_left,hr,if_pos hx.a,if_pos hx.b,
      if_pos hx.c,if_pos hx.d,if_pos hx.e,if_pos hx.f,if_pos hx.g,if_pos hx.h,if_pos hx.i]
    norm_num
  intro i
  by_contra hn
  have hp : (R i).m * u (R i).a ≤ mass R u :=
    single_le_sum (f := fun j => (R j).m * u (R j).a)
      (fun j _ => mul_nonneg (R j).nonneg (by unfold u;split <;> norm_num)) (mem_univ i)
  rw [he,show u (R i).a = 1 from if_neg hn,mul_one] at hp
  exact (hs.positive i).not_ge hp

lemma Data.triple_vector {p : ℝ → ℝ} {C : ℝ} (hp : Law p C) (x : V) (i : Fin 3) :
    ⟪vector R p x, f i⟫ =
    Triple.slope p (entry r f x i) (entry r f x (i+1)) (entry r f x (i+2)) := by
  let u (a : V) := p ⟪a,x⟫ * ⟪a,f i⟫
  have hv : Function.Even u := by
    intro a
    simp only [u,inner_neg_left,hp.odd,neg_mul_neg]
  have he : ⟪vector R p x, f i⟫ = mass R u / 2 := by
    rw [vector_test,mass,sum_div]
    exact sum_congr rfl fun _ _ => by unfold u;ring
  rw [he,h.three_mass _ hv]
  have hr (i : Fin 3) : ⟪rescale r (f i),x⟫ = entry r f x i := rfl
  simp only [u,pair,inner_sub_left,inner_add_left,h.dual,hr]
  have hj (a b : ℝ) : p (b-a) = -p (a-b) := by rw [← hp.odd,neg_sub]
  have ht : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases ht with rfl|rfl|rfl <;>
    norm_num [Triple.slope,show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
      show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide,
      show (1:Fin 3)+1 = 2 by decide,show (1:Fin 3)+2 = 0 by decide,
      show (2:Fin 3)+1 = 0 by decide,show (2:Fin 3)+2 = 1 by decide,
      hj (entry r f x 0) (entry r f x 1),hj (entry r f x 0) (entry r f x 2),
      hj (entry r f x 1) (entry r f x 2)] <;>
    ring_nf
end
end PolarHeat.ClassicalType
