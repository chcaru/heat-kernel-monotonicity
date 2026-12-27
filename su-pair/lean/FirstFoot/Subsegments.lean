/-
A single width condition certifies every subsegment directly against
curves. The parameter is affine, so the length is (b-a) times the speed.
-/
import FirstFoot.PointLength

open Matrix Real Finset Set

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {L a b c : ℝ} {u : Fin n → ℝ}

def Width (u : Fin n → ℝ) : Prop := ∃ c : ℝ, ∀ i, c-1/2 ≤ u i ∧ u i ≤ c+1/2

theorem Width.scaled (h : Width u) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ∃ w, ∀ i, |2*π*(v • u) i-w| ≤ π := by
  obtain ⟨c,h⟩ := h
  refine ⟨2*π*(v*c),fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have he : |v * u i - v*c| ≤ 1/2 := by
    obtain ⟨hl,hu⟩ := h i
    rw [abs_le]
    constructor <;> linarith only [hv.2,mul_le_mul_of_nonneg_left hl hv.1,
      mul_le_mul_of_nonneg_left hu hv.1]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*π by positivity)]

theorem point_zero : point (0 : Fin n → ℝ) = 1 := by
  rw [point,← diagonal_one]
  congr 1
  funext i
  simp [phase]

theorem sum_smul_zero (hu : ∑ i, u i = 0) (x : ℝ) : ∑ i, (x • u) i = 0 := by
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hu,mul_zero]

theorem HasLength.between (h : HasLength g L)
    (ha : g 0 = point (a • u)) (hb : g 1 = point (b • u))
    (hu : ∑ i, u i = 0) (hw : Width u) (hv : b-a ∈ Icc (0:ℝ) 1) :
    (b-a) * √(cost (generator u)) ≤ L := by
  have he := h.translate (sum_smul_zero hu (-a))
  obtain ⟨w,hh⟩ := hw.scaled hv
  rw [← length_smul u hv.1]
  refine he.lower ?_ ?_ (sum_smul_zero hu (b-a)) hh
  · rw [ha,← point_add,← add_smul,neg_add_cancel,zero_smul,point_zero]
  rw [hb,← point_add,← add_smul,neg_add_eq_sub]

def Minimizing (X : Mat n) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    let γ := fun r : ℝ => NormedSpace.exp (r • X)
    let len := (b-a) * √(cost X)
    HasLength (fun r => γ (a+(b-a)*r)) len ∧
    ∀ g L, HasLength g L → g 0 = γ a → g 1 = γ b → len ≤ L

theorem minimizing (hu : ∑ i, u i = 0) (hw : Width u) : Minimizing (generator u) := by
  intro a b ha hab hb
  simp only [← generator_smul,exponential]
  exact ⟨point_length hu a (sub_nonneg.mpr hab),
    fun _ _ h h0 h1 => h.between h0 h1 hu hw ⟨sub_nonneg.mpr hab,by linarith⟩⟩

end
end HeatKernel.FirstFoot.Turns
