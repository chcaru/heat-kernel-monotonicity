/-
The exponential curve realizes the lower bound. Left translation by a
diagonal special unitary matrix preserves the speed of every competitor.
-/
import FirstFoot.LengthBound

open Matrix Real Finset Set

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {L : ℝ} {u : Fin n → ℝ}

theorem phase_norm (x : ℝ) : Complex.normSq (phase x) = 1 := by
  have he : phase x = turn (2*π*x) := by
    unfold phase turn
    push_cast
    congr 1
    ring
  rw [he,turn_norm]

theorem speed_point (v : Fin n → ℝ) (V : Mat n) : speedSq (point v * V) = speedSq V := by
  simp only [speedSq,energy,colVec,point,diagonal_mul,Function.comp_apply,
    map_mul,phase_norm,one_mul]

theorem HasLength.translate (h : HasLength g L) (hu : ∑ i, u i = 0) :
    HasLength (fun r => point u * g r) L := by
  obtain ⟨hg,hc,S,ℓ,hℓ,h0,h1,hd⟩ := h
  refine ⟨fun r hr => Submonoid.mul_mem _ (point_special hu) (hg r hr),?_,
    S,ℓ,hℓ,h0,h1,?_⟩
  · intro i j
    simp only [point,diagonal_mul]
    exact continuousOn_const.mul (hc i j)
  intro r hr hs
  obtain ⟨V,hv,he⟩ := hd r hr hs
  exact ⟨_,hv.left (point u),by rw [speed_point]; exact he⟩

theorem speed_generator (u : Fin n → ℝ) : speedSq (generator u) = cost (generator u) := by
  rw [square_cost,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold energy colVec generator
  rw [sum_eq_single_of_mem j (mem_univ _),diagonal_apply_eq]
  · simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  intro i _ hi
  simp [diagonal_apply_ne _ hi]

theorem dpoint {f : ℝ → ℝ} {x v : ℝ} (hf : HasDerivAt f v x) (u : Fin n → ℝ) :
    VelocityAt (fun r => point (f r • u))
      (point (f x • u) * generator (v • u)) x := by
  intro i j
  rw [point,generator,diagonal_mul_diagonal]
  by_cases he : i = j
  · subst i
    simp only [point,diagonal_apply_eq,Function.comp_apply,phase,
      Pi.smul_apply,smul_eq_mul]
    exact ((hf.mul_const (u j)).ofReal_comp.mul_const _).cexp
  simp only [point,diagonal_apply_ne _ he]
  exact hasDerivAt_const _ _

theorem cost_smul (u : Fin n → ℝ) (v : ℝ) : cost (generator (v • u)) = v^2 * cost (generator u) := by
  rw [square_cost,square_cost]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  ring

theorem length_smul (u : Fin n → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    √(cost (generator (v • u))) = v * √(cost (generator u)) := by
  rw [cost_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv]

theorem point_length (hu : ∑ i, u i = 0) (a : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasLength (fun r => point ((a+v*r) • u)) (v * √(cost (generator u))) := by
  have hd (r : ℝ) : HasDerivAt (fun r => a+v*r) v r := by
    simpa using ((hasDerivAt_id' r).const_mul v).const_add a
  refine ⟨?_,?_,∅,fun r => (v * √(cost (generator u))) * r,by fun_prop,
    mul_zero _,mul_one _,?_⟩
  · intro r _
    exact point_special (by simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hu,mul_zero])
  · intro i j
    exact fun r _ => ((dpoint (hd r) u i j).continuousAt).continuousWithinAt
  intro r _ _
  refine ⟨_,dpoint (hd r) u,?_⟩
  rw [speed_point,speed_generator,length_smul u hv]
  simpa using (hasDerivAt_id' r).const_mul (v * √(cost (generator u)))

end
end HeatKernel.FirstFoot.Turns
