/-
Distance isometries act faithfully by composition of orthogonal matrices.
-/
import PolarHeat.RealizedAction

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

include h in
theorem ext {A B : H →L[ℝ] H} (he : ∀ x, A (b x) = B (b x)) : A = B := by
  have eq : A.toLinearMap = B.toLinearMap := LinearMap.ext_on h.spans (by
    rintro _ ⟨x,rfl⟩
    exact he x)
  exact ContinuousLinearMap.coe_injective eq

def rep (e : X ≃ᵢ X) : H →L[ℝ] H :=
  (h.equiv e).choose.toContinuousLinearEquiv.toContinuousLinearMap

theorem apply (e : X ≃ᵢ X) (x : X) : h.rep e (b x) = b (e x) :=
  (h.equiv e).choose_spec x

theorem norm (e : X ≃ᵢ X) (u : H) : ‖h.rep e u‖ = ‖u‖ :=
  (h.equiv e).choose.norm_map u

theorem inner (e : X ≃ᵢ X) (u v : H) : ⟪h.rep e u, h.rep e v⟫ = ⟪u,v⟫ :=
  (h.equiv e).choose.inner_map_map u v

theorem bound (e : X ≃ᵢ X) : ‖h.rep e‖ ≤ 1 :=
  (h.rep e).opNorm_le_bound zero_le_one (fun u => by rw [h.norm,one_mul])

theorem mul (e f : X ≃ᵢ X) : h.rep e * h.rep f = h.rep (f.trans e) := by
  apply h.ext
  intro x
  rw [mul_apply_eq_comp,h.apply,h.apply,h.apply]
  rfl

theorem one : h.rep (IsometryEquiv.refl X) = 1 := by
  apply h.ext
  intro x
  rw [h.apply]
  rfl

theorem inj_rep : Function.Injective h.rep := by
  intro e f he
  ext x
  exact h.inj (by rw [← h.apply,he,h.apply])

def group := Set.range h.rep

theorem mul_mem {A B : H →L[ℝ] H} (ha : A ∈ h.group) (hb : B ∈ h.group) :
    A * B ∈ h.group := by
  obtain ⟨e,rfl⟩ := ha
  obtain ⟨f,rfl⟩ := hb
  exact ⟨_,(h.mul e f).symm⟩

theorem one_mem : 1 ∈ h.group := ⟨_,h.one⟩

theorem pow_mem {A : H →L[ℝ] H} (ha : A ∈ h.group) (n : ℕ) : A^n ∈ h.group := by
  induction n with
  | zero => simpa only [pow_zero] using h.one_mem
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih ha

end
end PolarHeat.Representation.Full
