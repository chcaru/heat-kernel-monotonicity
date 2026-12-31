/-
Construct the product equivalence between the flat quotient and its individual block quotients.
-/
import PolarHeat.FlatBlockProjection
import PolarHeat.EuclideanProduct

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

variable (p : Family L S)
variable [FiniteDimensional ℝ V] [DiscreteTopology L] [∀ i, DiscreteTopology (group (S i))]
include p

lemma Family.products [IsZLattice ℝ L] :
    Nonempty (MetricProduct (Flat L) (fun i => Flat (group (S i)))) := by
  let Y := fun i => Flat (group (S i))
  choose v hv _ using fun (i : ι) (a : Y i) => short_lift a
  let f := fun a : ∀ i, Y i => proj L (∑ i, (v i (a i) : V))
  have hd (a b : ∀ i, Y i) : dist (f a) (f b)^2 = ∑ i, dist (a i) (b i)^2 := by
    simp only [dist_eq_norm,f,← map_sub,← sum_sub_distrib]
    have h := p.projected (fun i => v i (a i) - v i (b i))
    simp only [map_sub,hv] at h
    exact h
  have hi : Function.Injective f := by
    intro a b h
    funext i
    have hu := single_le_sum (f:=fun j => dist (a j) (b j)^2) (s:=univ)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [← hd,h,dist_self] at hu
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=a i) (y:=b i)])
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨x,hx,_⟩ := short_lift a
    obtain ⟨u,rfl⟩ := p.full x
    exact ⟨fun i => proj (group (S i)) (u i),(p.ident (fun i => hv i _)).trans hx⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e.symm,fun x y => ?_⟩
  have h := hd (e.symm x) (e.symm y)
  rwa [show f (e.symm x) = x from e.apply_symm_apply _,show f (e.symm y) = y from
    e.apply_symm_apply _] at h
end FlatBlocks
end
end PolarHeat
