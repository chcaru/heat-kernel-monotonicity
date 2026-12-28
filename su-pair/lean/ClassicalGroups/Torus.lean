/-
Independence of angular coordinates and the distance formula on each
torus, for any pole and any choices at spectral collisions.
-/
import ClassicalGroups.Model

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ}

theorem dist_nn (P Q : M.El) : 0 ≤ M.dist P Q := sqrt_nonneg _

theorem price_eq (P Q : M.El) {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ E}
    {a : ι → ℝ} (h : Resolves b P.val Q.val a) : price b P.val Q.val = 2 * M.dist P Q ^ 2 :=
  le_antisymm (M.price_le _ _ _) ((M.price_dist _ _).symm.trans_le (h.maximal _))

theorem coordinates_equal (P Q : M.El) {b : OrthonormalBasis M.Ax ℂ E}
    (hp : price b P.val Q.val = 2 * M.dist P Q ^ 2) {θ : Coord M.r}
    (he : ∀ i, costs b P.val Q.val i = |doubled M.G.extra θ i|) :
    ∃ σ : Equiv.Perm (Fin M.r), coords (M.angles P Q) = coords θ ∘ σ := by
  apply perm_of_sums
  intro f
  have h := (M.resolves P Q).histogram (hp.trans (M.price_dist _ _).symm)
    (fun u => f (point u))
  simp only [he,(M.resolves P Q).cost_eq] at h
  rw [doubled_hist θ M.G.extra (fun u => f (point u)),
    doubled_hist (M.angles P Q) M.G.extra (fun u => f (point u))] at h
  simp only [point_abs] at h
  exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_right_cancel h)).symm

theorem heat_basis (ht : 0 < t) (P Q : M.El) {b : OrthonormalBasis M.Ax ℂ E}
    (hp : price b P.val Q.val = 2 * M.dist P Q ^ 2) {θ : Coord M.r}
    (he : ∀ i, costs b P.val Q.val i = |doubled M.G.extra θ i|) :
    M.heat t P Q = M.G.angular t θ := by
  obtain ⟨σ,hσ⟩ := M.coordinates_equal P Q hp he
  rw [heat,angular,hσ,M.G.radial_symmetric ht]
  rfl

theorem heat_turn (ht : 0 < t) (P : M.El) (b : Frame M.T M.r M.G.extra)
    {θ : Coord M.r} (h : Principal θ) :
    M.heat t P (P * b.rotate θ) = M.G.angular t θ :=
  M.heat_basis ht _ _ (M.price_eq _ _ (resolves_rotate b P h)) (resolves_rotate b P h).cost_eq

theorem dist_turn (P : M.El) (b : Frame M.T M.r M.G.extra)
    {θ : Coord M.r} (h : Principal θ) :
    M.dist P (P * b.rotate θ) = √(∑ i, θ i ^ 2) := by
  have hh := resolves_rotate b P h
  have hp := (M.price_eq _ _ hh).symm.trans (price_doubled hh)
  have he := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hp
  rw [← he,sqrt_sq (M.dist_nn ..)]

theorem dist_symm (P Q : M.El) : M.dist P Q = M.dist Q P := by
  have h (P Q : M.El) : M.dist P Q ≤ M.dist Q P := by
    have hh := M.price_le Q P (M.frame P Q).b
    have e (v : OrthonormalBasis M.Ax ℂ E) : price v Q.val P.val = price v P.val Q.val := by
      simp only [price,costs,angle_comm Q.val P.val]
    rw [e,M.price_dist] at hh
    nlinarith [M.dist_nn Q P]
  exact le_antisymm (h P Q) (h Q P)

theorem dist_zero (P Q : M.El) : M.dist P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hs : ∑ i, M.angles P Q i ^ 2 = 0 :=
      (sqrt_eq_zero (by positivity : 0 ≤ ∑ i, M.angles P Q i ^ 2)).mp h
    have he : M.angles P Q = 0 := funext fun i =>
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (mem_univ i))
    have hh := M.rotate_angles P Q
    rwa [he,Frame.rotate_zero,mul_one] at hh
  · rintro rfl
    have h := M.dist_turn P (M.frame P P)
      (show Principal (0 : Coord M.r) from fun i => by simp [pi_pos.le])
    simpa using h
end Model

end Polar
end
end HeatKernel.ClassicalGroups
