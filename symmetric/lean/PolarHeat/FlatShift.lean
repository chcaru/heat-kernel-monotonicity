/-
Transvections of a flat. Their commutators fix the flat pointwise and are central.
-/
import PolarHeat.FlipEquiv

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [MetricSpace X] {S : Symmetries X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {a : X} {f : V → X}


structure Transvection (M : LocalFlats X L) where
  pole : X
  chart : V → X
  mem : chart ∈ M.charts pole
  S : Symmetries X

namespace Transvection
variable (T : Transvection M)

def rev (x : V) := T.S.reflection M.joining (T.chart x)
def shift (x : V) := T.rev ((1/2:ℝ) • x) * T.rev 0

omit [InnerProductSpace ℝ V] in
@[simp] lemma rev_inv (x : V) : (T.rev x)⁻¹ = T.rev x := rfl

omit [InnerProductSpace ℝ V] in
lemma rev_rev (x : V) : T.rev x * T.rev x = 1 := by
  exact (T.rev_inv x) ▸ inv_mul_cancel (T.rev x)

lemma reversed (x y : V) : T.rev x (T.chart y) = T.chart (x+x-y) :=
  LocalFlats.reflected T.mem T.S x y

lemma identity : T.shift 0 = 1 := by rw [shift,smul_zero,T.rev_rev]

lemma on_flat (x y : V) : T.shift x (T.chart y) = T.chart (x+y) := by
  rw [shift,IsometryEquiv.mul_apply,T.reversed,T.reversed]
  congr 1;module

omit [InnerProductSpace ℝ V] in
lemma conjugate (e : X ≃ᵢ X) (x y : V) (he : e (T.chart x) = T.chart y) :
    e * T.rev x * e⁻¹ = T.rev y := by
  rw [rev,T.S.conj,he];rfl

lemma triple (x y : V) : T.shift x * T.shift y * T.shift x = T.shift (x+x+y) := by
  have h (u v : V) : T.rev u * T.rev v * T.rev u = T.rev (u+u-v) :=
    T.conjugate _ _ _ (T.reversed u v)
  simp only [shift]
  let u := (1/2:ℝ) • x
  let v := (1/2:ℝ) • y
  rw [mul_assoc (T.rev u),← mul_assoc (T.rev 0),h 0 v,← mul_assoc,h u]
  congr 2
  unfold u v
  module

lemma twice (x : V) : T.shift x * T.shift x = T.shift (x+x) := by
  simpa only [add_zero,T.identity,mul_one] using T.triple x 0

lemma fixes (e : X ≃ᵢ X) (h : ∀ x,e (T.chart x) = T.chart x) (x : V) :
    e * T.shift x = T.shift x * e := by
  have he (x) : e * T.rev x = T.rev x * e := mul_inv_eq_iff_eq_mul.mp (T.conjugate _ _ _ (h x))
  rw [shift,← mul_assoc,he,mul_assoc,he,← mul_assoc]

def defect (x y : V) := (T.shift y * T.shift x)⁻¹ * (T.shift x * T.shift y)

lemma central (x y z : V) : T.defect x y * T.shift z = T.shift z * T.defect x y := by
  apply T.fixes
  intro v
  apply (T.shift y * T.shift x).injective
  rw [← IsometryEquiv.mul_apply,defect,← mul_assoc,mul_inv_cancel,one_mul]
  simp only [IsometryEquiv.mul_apply,T.on_flat]
  congr 1
  abel

end Transvection
end
end PolarHeat
