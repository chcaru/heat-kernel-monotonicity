/-
The model operator on the flat with homogeneous incident roots.
-/
import PolarHeat.GaussianTime
import PolarHeat.Derivatives

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}


def FreePoint (S : ι → Factor V) (y : V) := ∀ i, ⟪(S i).a,y⟫ ≠ 0

lemma product_D (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v y : V) :
    D v (f*g) y = D v f y * g y + f y * D v g y := by
  have hh := (at_zero hf y v).mul (at_zero hg y v)
  simpa using! (at_zero (hf.mul hg) y v).unique hh

lemma product_DD (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v y : V) :
    D v (D v (f*g)) y =
    D v (D v f) y * g y + f y * D v (D v g) y + 2* D v f y * D v g y := by
  have hh := ((at_zero (smoothD hf v) y v).mul (at_zero hg y v)).add
    ((at_zero hf y v).mul (at_zero (smoothD hg v) y v))
  have he := at_zero (smoothD (show ContDiff ℝ ∞ (f*g) from hf.mul hg) v) y v
  simp only [product_D hf hg] at he
  have ht := he.unique hh
  simp only [zero_smul, add_zero] at ht
  linarith

variable [FiniteDimensional ℝ V]

def exponent (S : ι → Factor V) := (Module.finrank ℝ V : ℝ) + ∑ i,(S i).m

def coneOp (S : ι → Factor V) (f : V → ℝ) (y : V) :=
  (∑ i, let e := stdOrthonormalBasis ℝ V i; D e (D e f) y) +
    ∑ i,(S i).m / ⟪(S i).a,y⟫ * D (S i).a f y

lemma expansion_D (v : V) (f : V → ℝ) (y : V) :
    ∑ i, ⟪stdOrthonormalBasis ℝ V i,v⟫ * D (stdOrthonormalBasis ℝ V i) f y =
      D v f y := by
  let b := stdOrthonormalBasis ℝ V
  have ht := congrArg (fderiv ℝ f y) (b.sum_repr v)
  simpa only [D,OrthonormalBasis.repr_apply_apply,map_sum,map_smul,smul_eq_mul] using ht

lemma cone_product (S : ι → Factor V) (y : V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {v : V} {a : ℝ}
    (hv : ∀ w,D w f y = a * ⟪w,v⟫) :
    coneOp S (f*g) y = coneOp S f y * g y + f y * coneOp S g y + 2*a*D v g y := by
  simp only [coneOp,product_DD hf hg,product_D hf hg,mul_add,sum_add_distrib,add_mul]
  have hE : (∑ i, 2 * D (stdOrthonormalBasis ℝ V i) f y * D (stdOrthonormalBasis ℝ V i) g y) =
      2*a*D v g y := by
    rw [← expansion_D v g,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hv]
    ring
  rw [hE]
  simp only [mul_left_comm ((S _).m / _) (f y),← mul_assoc ((S _).m / _) (D _ f y),
    ← sum_mul,← mul_sum]
  ring
end
end PolarHeat.Face
