/-
Multiplication and inversion of frame changes adjusted by the connected stabilizer.
-/
import PolarHeat.PolarFrames

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M} {E X I : Type} [TopologicalSpace E] [TopologicalSpace X]
namespace Frames
variable (p : M.Frames E X) {a b c : E}

structure Link (a b : E) (U : H →L[ℝ] H) : Prop where
  same : p.proj a = p.proj b
  normal : U ∈ p.N.carrier
  by_stab : ∃ W ∈ (p.stab (p.proj a)).carrier, star (p.g a) * W * p.g b = U

theorem link_exists (e : p.proj a = p.proj b) : ∃ U, p.Link a b U := by
  obtain ⟨W,hw,h⟩ := p.compare a b e
  exact ⟨_,e,h,W,hw,rfl⟩

theorem direct (e : p.proj a = p.proj b) (h : star (p.g a) * p.g b ∈ p.N.carrier) :
    p.Link a b (star (p.g a) * p.g b) :=
  ⟨e,h,1,(p.stab _).one,by rw [mul_one]⟩

theorem link_refl (a : E) : p.Link a a 1 :=
  ⟨rfl,p.N.one,1,(p.stab _).one,by rw [mul_one,(M.unitary (p.mem a).1).2]⟩

variable {p}

theorem Link.symm (h : p.Link a b U) : p.Link b a (star U) := by
  obtain ⟨he,hn,W,hw,rfl⟩ := h
  refine ⟨he.symm,p.N.inv hn,star W,he ▸ (p.stab _).inv hw,?_⟩
  rw [star_mul,star_mul,star_star,mul_assoc]

theorem Link.trans (h : p.Link a b U) (k : p.Link b c V) : p.Link a c (U*V) := by
  obtain ⟨he,hn,W,hw,rfl⟩ := h
  obtain ⟨hf,hm,Z,hz,rfl⟩ := k
  rw [← he] at hz
  refine ⟨he.trans hf,p.N.mul hn hm,W*Z,(p.stab _).mul hw hz,?_⟩
  simp only [mul_assoc]
  rw [← mul_assoc (p.g b) (star (p.g b)),(M.unitary (p.mem b).1).1,one_mul]

theorem Link.diff (h : p.Link a b U) (k : p.Link a b V) : p.Link a a (U * star V) :=
  h.trans k.symm
end Frames
end SymmetricPair
end
end PolarHeat
