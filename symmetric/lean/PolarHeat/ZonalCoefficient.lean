/-
Linear dual basis from the orthogonal tensor norms.
-/
import PolarHeat.SphereProjection
import PolarHeat.SphereSpan

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ} {F G : V → ℝ}

open scoped Classical in
def dual (r s : ℝ) (f : Fin (n+1) → V) (T : (V → ℝ) →ₗ[ℝ] ℝ)
    (J : Fin (n+1) → ℕ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun F := if Aligned J then T (tensor r s f J * F) / (sizeSq s J * T 1) else 0
  map_add' F G := by
    split <;> simp [mul_add,map_add,add_div]
  map_smul' c F := by
    split <;> simp [mul_div_assoc]

theorem Pole.pairing (p : Pole r s f D T) (hs : 0 < s)
    (J : Fin (n+1) → ℕ) (hb : Aligned B) :
    dual r s f T J (tensor r s f B) = if J = B then 1 else 0 := by
  classical
  simp only [dual,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases hj : Aligned J
  · rw [if_pos hj,p.norm _ _ hj hb,gram_eq]
    split
    · exact div_self (mul_pos (size_pos hs J) p.pos).ne'
    simp
  rw [if_neg hj,if_neg (fun h : J = B => hj (h.symm ▸ hb))]

end Spheres
end
end PolarHeat.ClassicalType
