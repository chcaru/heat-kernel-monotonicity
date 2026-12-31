/-
A surjection whose fibers respect products transports the group law to its target.
-/
import PolarHeat.LieGroupCover

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [Group X] {p : X → Y}

def Compatible (p : X → Y) :=
  ∀ x x' y y', p x = p x' → p y = p y' → p (x*y) = p (x'*y')

theorem Compatible.descend (h : Compatible p) (hp : Function.Surjective p) :
    ∃ (_ : Group Y) (F : X →* Y), (F : X → Y) = p := by
  let s := Function.surjInv hp
  have hs (y) : p (s y) = y := Function.surjInv_eq hp y
  letI : Mul Y := ⟨fun a b => p (s a * s b)⟩
  letI : One Y := ⟨p 1⟩
  letI : Inv Y := ⟨fun a => p (s a)⁻¹⟩
  have hm (x y) : p x * p y = p (x*y) := h _ _ _ _ (hs _) (hs _)
  have ho : (1 : Y) = p 1 := rfl
  letI : Group Y :=
    { mul_assoc := by
        intro a b c
        obtain ⟨x,rfl⟩ := hp a
        obtain ⟨y,rfl⟩ := hp b
        obtain ⟨z,rfl⟩ := hp c
        rw [hm,hm,hm,hm,mul_assoc]
      one_mul := by intro a; obtain ⟨x,rfl⟩ := hp a; rw [ho,hm,one_mul]
      mul_one := by intro a; obtain ⟨x,rfl⟩ := hp a; rw [ho,hm,mul_one]
      inv_mul_cancel := by
        intro a
        change p (s a)⁻¹ * a = p 1
        exact (congrArg (p (s a)⁻¹ * ·) (hs a).symm).trans (by rw [hm,inv_mul_cancel]) }
  exact ⟨_,⟨⟨p,rfl⟩,fun x y => (hm x y).symm⟩,rfl⟩

end
end PolarHeat.Riemann
