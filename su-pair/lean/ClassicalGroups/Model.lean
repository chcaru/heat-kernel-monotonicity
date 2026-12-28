/-
The group heat kernel is the radial heat solution at the spectrum of
the relative element. The definitions below are independent of the
chosen spectral frame and branch of each angle.
-/
import ClassicalGroups.Cost

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

variable {r e : ℕ} {T : Anti E}

theorem extra_le (G : Family) : G.extra ≤ 1 := by cases G <;> simp [extra]

theorem principal_doubled {θ : Coord r} (h : Principal θ) (i : Axis r e) :
    |doubled e θ i| ≤ π := by
  rcases i with (i|i)|j
  · exact h i
  · simpa only [doubled,Sum.elim_inl,Sum.elim_inr,abs_neg] using h i
  · exact (abs_zero.trans_le pi_pos.le)

theorem resolves_rotate (b : Frame T r e) (P : group T) {θ : Coord r} (h : Principal θ) :
    Resolves b.b P.val (P * b.rotate θ).val (doubled e θ) := by
  refine ⟨principal_doubled h,fun i => ?_⟩
  change P.val ((b.rotate θ).val (b.b i)) = _
  rw [b.rotate_apply,map_smul]

theorem price_doubled {P Q : Motion E} {b : OrthonormalBasis (Axis r e) ℂ E}
    {θ : Coord r} (h : Resolves b P Q (doubled e θ)) :
    price b P Q = 2 * ∑ j, θ j ^ 2 := by
  have he := doubled_hist θ e (fun x => x^2)
  simpa only [h.price_eq,sq_abs,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero] using he

structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  G : Family
  r : ℕ
  T : Anti E
  rank_pos : 0 < r
  dim : Module.finrank ℂ E = 2*r + G.extra
  kind : T.sign = if G = .compactSp then -1 else 1

namespace Model

variable (M : Model E)

abbrev El := ↥(group M.T)
abbrev Ax := Axis M.r M.G.extra

variable [FiniteDimensional ℂ E]

theorem resolve (P Q : M.El) :
    ∃ (b : Frame M.T M.r M.G.extra) (θ : Coord M.r), Principal θ ∧ P * b.rotate θ = Q := by
  obtain ⟨b,θ,h,e⟩ := turn_exists M.rank_pos (extra_le M.G) M.dim (P⁻¹ * Q)
  exact ⟨b,θ,h,by rw [e,mul_inv_cancel_left]⟩

def frame (P Q : M.El) := (M.resolve P Q).choose

def angles (P Q : M.El) := (M.resolve P Q).choose_spec.choose

theorem angles_bound (P Q : M.El) : Principal (M.angles P Q) :=
  (M.resolve P Q).choose_spec.choose_spec.1

theorem rotate_angles (P Q : M.El) : P * (M.frame P Q).rotate (M.angles P Q) = Q :=
  (M.resolve P Q).choose_spec.choose_spec.2

theorem resolves (P Q : M.El) :
    Resolves (M.frame P Q).b P.val Q.val (doubled M.G.extra (M.angles P Q)) := by
  have h := resolves_rotate (M.frame P Q) P (M.angles_bound P Q)
  rw [M.rotate_angles] at h
  exact h

def heat (t : ℝ) (P Q : M.El) := M.G.angular t (M.angles P Q)

def dist (P Q : M.El) := √(∑ i, M.angles P Q i ^ 2)

theorem price_dist (P Q : M.El) : price (M.frame P Q).b P.val Q.val = 2 * M.dist P Q ^ 2 := by
  rw [dist,sq_sqrt (by positivity),price_doubled (M.resolves P Q)]

theorem price_le {ι : Type*} [Fintype ι] (P Q : M.El) (v : OrthonormalBasis ι ℂ E) :
    price v P.val Q.val ≤ 2 * M.dist P Q ^ 2 :=
  ((M.resolves P Q).maximal v).trans_eq (M.price_dist P Q)

end Model
end Polar
end
end HeatKernel.ClassicalGroups
