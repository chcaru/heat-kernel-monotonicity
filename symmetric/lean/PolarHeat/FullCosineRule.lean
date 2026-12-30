/-
The cosine rule including aligned directions and both singular poles by closedness of bounded-length attainment.
-/
import PolarHeat.TransverseRadius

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

open Module

variable {M} (g : M.Spherical D r) [FiniteDimensional ℝ T]
include g

theorem Spherical.cosine_general {a b : T} (ha : a ∈ D) (hb : b ∈ D)
    (hu : ‖a‖ = r) (hv : ‖b‖ = r) {k : ℝ} (hk : |k| < 1)
    (he : ⟪a,b⟫ = k*r^2) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) π) :
    M.AtAngle D r (M.travel (s • a) (M.point (t • b)))
      (cos t * cos s - k * sin t * sin s) := by
  have hh : Continuous (fun u : ℝ => M.travel (s • a) (M.point (u • b))) :=
    (M.travel _).continuous.comp (M.smooth_point.continuous.comp (by fun_prop))
  have hu' := M.closed_angle (D := D) g.pos hh
    (z := fun u => cos u * cos s - k * sin u * sin s) (by fun_prop)
  rw [← closure_Ioo pi_pos.ne] at ht
  exact closure_minimal (fun _ hx => g.cosine_open ha hb hu hv hk he s hx) hu' ht

set_option maxHeartbeats 600000 in
theorem Spherical.cosine (hd : 2 ≤ finrank ℝ D) {a b : T} (ha : a ∈ D) (hb : b ∈ D)
    (hu : ‖a‖ = r) (hv : ‖b‖ = r) {k : ℝ} (he : ⟪a,b⟫ = k*r^2)
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) π) :
    M.AtAngle D r (M.travel (s • a) (M.point (t • b)))
      (cos t * cos s - k * sin t * sin s) := by
  have hk : |k| ≤ 1 := by
    have h := abs_real_inner_le_norm a b
    rw [hu,hv,he,abs_mul,abs_of_nonneg (sq_nonneg r),← sq] at h
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos g.pos)).mp (by rwa [one_mul])
  rcases lt_or_eq_of_le hk with hl|hl
  · exact g.cosine_general ha hb hu hv hl he s ht
  obtain ⟨w,hw,hn,ho,hz⟩ := skew_radius hd g.pos ha hu hv
    (by rw [he,abs_mul,hl,one_mul,abs_of_nonneg (sq_nonneg r)])
  let f := fun u : ℝ => cos u • a + sin u • w
  have hc : Continuous M.travel := (MatrixFlow.smooth.comp M.P.contDiff).continuous
  have hc' : Continuous (fun u : ℝ => M.travel (s • f u) (M.point (t • b))) := by
    unfold f
    fun_prop
  have hh := M.closed_angle (D := D) g.pos hc'
    (z := fun u => cos t * cos s - (cos u * k) * sin t * sin s) (by fun_prop)
  have hs : Set.Ioo (0:ℝ) π ⊆ {u | M.AtAngle D r (M.travel (s • f u) (M.point (t • b)))
      (cos t * cos s - (cos u * k) * sin t * sin s)} := by
    intro u h
    apply g.cosine_general _ hb _ hv _ _ s ht
    · exact D.add_mem (D.smul_mem _ ha) (D.smul_mem _ hw)
    · apply (sq_eq_sq₀ (norm_nonneg _) g.pos.le).mp
      unfold f
      rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
        Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,ho,hu,hn]
      linear_combination r^2 * Real.sin_sq_add_cos_sq u
    · rw [abs_mul,hl,mul_one]
      nlinarith [sq_abs (cos u),sin_sq_add_cos_sq u,
        sq_pos_of_pos (sin_pos_of_pos_of_lt_pi h.1 h.2)]
    unfold f
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,he,hz,mul_zero,add_zero,mul_assoc]
  have h0 := closure_minimal hs hh
  rw [closure_Ioo pi_pos.ne] at h0
  have H0 := h0 (Set.left_mem_Icc.mpr pi_pos.le)
  simpa [f] using H0

end SymmetricPair
end
end PolarHeat
