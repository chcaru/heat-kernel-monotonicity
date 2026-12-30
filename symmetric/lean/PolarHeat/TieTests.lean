/-
Both eigenfunctions at multiplicities one and three are normalized and orthogonal. Their exact squared norms are 1/44 and 1/84.
-/
import PolarHeat.TieCoefficients
import PolarHeat.RightCoefficient

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

def unitVector (a b c : V) := (1/4:ℝ) • (vector a b c + 1)

lemma eigen_unit (h : Setting r 1 3 a b c R L) (hv : e = vectorPrice 2 1 3 / r) :
    Test L R e (unitVector a b c) := by
  have ht := start_vector h hv (by norm_num)
  refine ⟨fun x z hz => ?_,contDiff_const.smul ht.2.1,fun x hx => ?_⟩
  · simp only [unitVector,Pi.smul_apply,ht.1 x z hz]
  rw [unitVector,Riemann.radial_scalar R
    (contDiff_infty.mp ht.2.1 2).contDiffAt _,ht.2.2 x hx,Pi.smul_apply,smul_eq_mul]
  ring

lemma normalization (h : Setting r 1 3 a b c R L) (p : Moments L R e G T (T 1)) :
    unitVector a b c 0 = 1 ∧ product a b c 0 = 1 ∧
    T (unitVector a b c) = 0 ∧ T (product a b c) = 0 ∧
    T (unitVector a b c * product a b c) = 0 ∧
    T (unitVector a b c * unitVector a b c) = T 1/44 ∧
    T (product a b c * product a b c) = T 1/84 := by
  obtain ⟨hv,hp,hu⟩ := norms h p (by norm_num)
  obtain ⟨ha,hb⟩ := odd_means h p
  refine ⟨by norm_num [unitVector,vector,sig,Z,angle],by simp [product,spin,angle],?_,ha,?_,?_,?_⟩
  · simp [unitVector,hv]
  · simp [unitVector,add_mul,ha,hb]
  · simp only [unitVector,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one,
      map_smul,map_add,smul_eq_mul,hv]
    linarith only [hu]
  linarith only [hp]

end
end PolarHeat.ClassicalType.Band
