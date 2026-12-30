/-
Cosine rule in transverse general position. Endpoint attainment of a prescribed arc length is closed.
-/
import PolarHeat.MeridianRotation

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

/-- Attainment by a vector of the length set by the spherical cosine rule. -/
def AtAngle (D : Submodule ℝ T) (r : ℝ) (x : H) (z : ℝ) :=
  ∃ v ∈ D, M.point v = x ∧ ‖v‖ = r * arccos z

theorem closed_angle [FiniteDimensional ℝ T] {Y : Type} [TopologicalSpace Y]
    {x : Y → H} {z : Y → ℝ} (hr : 0 < r) (hx : Continuous x) (hz : Continuous z) :
    IsClosed {u | M.AtAngle D r (x u) (z u)} := by
  let K := (D : Set T) ∩ Metric.closedBall 0 (r*π)
  let g := fun v : T => (M.point v,‖v‖)
  have hk : IsCompact K :=
    (isCompact_closedBall ..).inter_left D.closed_of_finiteDimensional
  let f := fun u : Y => (x u,r * arccos (z u))
  have hc : Continuous f := hx.prodMk (continuous_const.mul (continuous_arccos.comp hz))
  convert (hk.image (show Continuous g from M.smooth_point.continuous.prodMk
    continuous_norm)).isClosed.preimage hc using 1
  ext u
  constructor
  · rintro ⟨v,hv,he,hn⟩
    refine ⟨v,⟨hv,?_⟩,Prod.ext he hn⟩
    rw [Metric.mem_closedBall,dist_zero_right,hn]
    exact mul_le_mul_of_nonneg_left (arccos_le_pi _) hr.le
  rintro ⟨v,⟨hv,_⟩,he⟩
  exact ⟨v,hv,congrArg Prod.fst he,congrArg Prod.snd he⟩

variable {M} (g : M.Spherical D r)
include g

theorem Spherical.cosine_open {a b : T} (ha : a ∈ D) (hb : b ∈ D)
    (hu : ‖a‖ = r) (hv : ‖b‖ = r) {k : ℝ} (hk : |k| < 1)
    (he : ⟪a,b⟫ = k*r^2) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) π) :
    M.AtAngle D r (M.travel (s • a) (M.point (t • b)))
      (cos t * cos s - k * sin t * sin s) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have c := Meridian.rotate ha hb g.pos hu hv (sin_sq_add_cos_sq t) hs hk he
  have hi := c.developed g s
  have hz : Meridian.develop (Meridian.heightAt (cos t) (sin t) k)
      (Meridian.horizontal a b (cos t) (sin t) k) 0 = t • b := by
    simp [Meridian.develop,Meridian.dir,Meridian.heightAt,Meridian.horizontal,
      Meridian.offset,arccos_cos ht.1.le ht.2.le,inv_smul_smul₀ hs.ne']
  rw [hz] at hi
  obtain ⟨hd,hn⟩ := c.direction g.pos s
  refine ⟨_,D.smul_mem _ hd,hi,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (arccos_nonneg _),hn,mul_comm]
  rfl

end SymmetricPair
end
end PolarHeat
