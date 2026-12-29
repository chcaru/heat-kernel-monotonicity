/-
Orthogonal factors are full lattices in their own real spans. Transport the lists and the same rising endpoint.
-/
import PolarHeat.FlatRay
import PolarHeat.FlatLabel

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Deck FlatLaw

variable {L S T : Submodule ℤ V} {W : Submodule ℝ V}


lemma Block.include_subspace {U : Submodule ℤ W} (h : Block U) :
    Block (U.map (W.subtype.restrictScalars ℤ)) := by
  cases h with
  | line x hx =>
    rw [Submodule.map_span,Set.image_singleton]
    exact .line _ (fun h => hx (Subtype.ext h))
  | triangular r x y hp hx hy he =>
    rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    exact .triangular _ _ _ hp hx hy he
  | checkerboard r x a b c hp hx ha hb hc xa xb xc ab ac bc =>
    simp only [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    exact .checkerboard _ _ _ _ _ hp hx ha hb hc xa xb xc ab ac bc

lemma FlatList.include_subspace {U : Submodule ℤ W} (h : FlatList U) :
    FlatList (U.map (W.subtype.restrictScalars ℤ)) := by
  induction h with
  | empty => rw [Submodule.map_bot];exact .empty
  | cons e b _ ih =>
    refine .cons ⟨by rw [e.eq,Submodule.map_sup],?_⟩ b.include_subspace ih
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact e.ortho x hx y hy

lemma Split.join_list (e : Split L S T) (h : FlatList S) (g : FlatList T) : FlatList L := by
  induction h generalizing L T with
  | empty => simpa only [e.eq,bot_sup_eq] using g
  | @cons U A B f a _ ih =>
    refine .cons (e.trans f) a (ih ⟨rfl,?_⟩ g)
    exact fun x hx => e.ortho x (f.symm.le hx)

def hull (S : Submodule ℤ V) := Submodule.span ℝ (S : Set V)

lemma hull_full (S : Submodule ℤ V) [DiscreteTopology S] :
    IsZLattice ℝ (periodsIn S (hull S)) := by
  let W := hull S
  have he : W.subtype '' (periodsIn S W : Set W) = (S : Set V) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩;exact hy
    intro hx
    exact ⟨⟨x,Submodule.subset_span hx⟩,hx,rfl⟩
  constructor
  apply Submodule.map_injective_of_injective W.subtype_injective
  rw [Submodule.map_span,Submodule.map_subtype_top,he]
  rfl

lemma from_hull (h : FlatList (periodsIn S (hull S))) : FlatList S := by
  have he := h.include_subspace
  rw [periodsIn,Submodule.map_comap_eq_self] at he
  · exact he
  intro x hx
  exact ⟨⟨x,Submodule.subset_span hx⟩,rfl⟩

def hull_equiv (S : Submodule ℤ V) : periodsIn S (hull S) ≃ S where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,Submodule.subset_span x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma hull_theta (S : Submodule ℤ V) (t : ℝ) (x : hull S) :
    theta S t (x:V) = theta (periodsIn S (hull S)) t x := by
  rw [theta,← (hull_equiv S).tsum_eq];rfl

lemma Split.lift_rise [FiniteDimensional ℝ V] [DiscreteTopology L] (e : Split L S T)
    (h : RayRise (periodsIn S (hull S))) : RayRise L := by
  obtain ⟨x,hx,hn,hp⟩ := h
  haveI : DiscreteTopology T := discrete_subperiod e.symm.le
  have ho : Orth (x:V) T := by
    intro z hz
    have hm : hull S ≤ (ℝ ∙ z)ᗮ := Submodule.span_le.mpr fun u hu =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (e.ortho u hu z hz)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hm x.property)
  have hc : InCell S (x:V) := ⟨S.zero_mem,fun z hz =>
    hx.2 (⟨z,Submodule.subset_span hz⟩ : hull S) hz⟩
  refine ⟨x,(e.contacts_iff ho 0).mpr hc,fun h₀ => hn (Subtype.ext h₀),?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with t ht ht'
  have h₁ : 0 < (4*t)⁻¹ := by positivity
  obtain ⟨d,hd,hd'⟩ := ht
  refine ⟨_,mul_pos hd (theta_positive T h₁ 0),?_⟩
  refine (hd'.mul_const (theta T (4*t)⁻¹ 0)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  have hu : Orth ((u:ℝ) • (x:V)) T := fun z hz => by
    rw [real_inner_smul_left,ho z hz,mul_zero]
  simpa only [flatKernel,add_zero,← Submodule.coe_smul,hull_theta] using
    e.factor h₁ hu (y := 0) (by simp [Orth]) (by simp)
end
end PolarHeat
