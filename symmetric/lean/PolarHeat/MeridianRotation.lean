/-
Rotate in the plane spanned by the pole and a radius, with an explicit strict bound away from both poles.
-/
import PolarHeat.MeridianDevelopment

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

namespace Meridian
variable {a : T} {z : ℝ → ℝ} {y : ℝ → T} (c : Meridian D r a z y)

def heightAt (h m k t : ℝ) := h * cos t - k*m * sin t

def offset (h m k t : ℝ) := h * sin t + k*m * (cos t - 1)

def horizontal (a b : T) (h m k t : ℝ) := m • b + offset h m k t • a

theorem height_id (h m k t : ℝ) :
    heightAt h m k t ^ 2 + (offset h m k t + k*m)^2 = h^2 + (k*m)^2 := by
  unfold heightAt offset
  linear_combination (h^2 + (k*m)^2) * Real.sin_sq_add_cos_sq t

theorem inside {h m k : ℝ} (hn : m^2 + h^2 = 1) (hm : 0 < m) (hk : |k| < 1)
    (t : ℝ) : heightAt h m k t ∈ Set.Ioo (-1:ℝ) 1 := by
  have ht : k^2 < 1 := by nlinarith [sq_abs k,abs_nonneg k]
  have hl : (k*m)^2 < m^2 := by
    rw [mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_pos hm) ht
  have he : heightAt h m k t ^ 2 < 1 := by
    nlinarith [height_id h m k t,sq_nonneg (offset h m k t + k*m)]
  constructor <;> nlinarith

theorem rotate {b : T} (ha : a ∈ D) (hb : b ∈ D) (hr : 0 < r)
    (hu : ‖a‖ = r) (hv : ‖b‖ = r) {h m k : ℝ} (hn : m^2 + h^2 = 1) (hm : 0 < m)
    (hk : |k| < 1) (he : ⟪a,b⟫ = k*r^2) :
    Meridian D r a (heightAt h m k) (horizontal a b h m k) where
  axis := ha
  inPart _ := D.add_mem (D.smul_mem _ hb) (D.smul_mem _ ha)
  interior := inside hn hm hk
  norm t := by
    rw [horizontal,norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,hv,hu,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm a,he]
    linear_combination r^2 * height_id h m k t + r^2 * hn
  height t := by
    have hd := ((Real.hasDerivAt_cos t).const_mul h).sub ((Real.hasDerivAt_sin t).const_mul (k*m))
    unfold horizontal
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,he,
      real_inner_self_eq_norm_sq,hu]
    have eq : -((m * (k * r ^ 2) + offset h m k t * r ^ 2) / r ^ 2) =
        h * -sin t - k*m*cos t := by
      unfold offset
      field_simp
      ring
    rw [eq]
    exact hd
  tangent t := by
    have hd : HasDerivAt (offset h m k) (heightAt h m k t) t := by
      have ht := ((Real.hasDerivAt_sin t).const_mul h).add
        (((Real.hasDerivAt_cos t).sub_const 1).const_mul (k*m))
      rw [heightAt,sub_eq_add_neg,← mul_neg]
      exact ht
    exact (hd.smul_const a).const_add _

end Meridian

end SymmetricPair
end
end PolarHeat
