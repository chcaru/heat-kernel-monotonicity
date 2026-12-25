/-
Leading confluent determinant for the ordinary series and its positive-time scalar.
-/
import FirstFoot.SlopeModes

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ} {y t : ℝ} {f : Heat n} {a : DualHeat.Sites n}

def leading (a : DualHeat.Sites n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => character (n-1) (a.r j) (a.y j) 0 i.val

theorem entry_limit (a : DualHeat.Sites n) (i j : Fin n) :
    Tendsto (fun t => interpolated a t 0 i j) (𝓝[>] (0:ℝ)) (𝓝 (leading a i j)) := by
  refine (unique_mode i (a.r j) (a.y j) 0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (interpolated_apply a ht 0 i j).symm

theorem determinant_limit (a : DualHeat.Sites n) :
    Tendsto (fun t => (interpolated a t 0).det) (𝓝[>] (0:ℝ)) (𝓝 (leading a).det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum univ fun σ _ => Tendsto.const_mul _
    (tendsto_finsetProd univ fun i _ => entry_limit a (σ i) i)

def multiplier (n : ℕ) (t : ℝ) : ℂ :=
  (inverse n).det * (↑((∏ i : Fin n, (bell (n-1) t i.val)⁻¹) * scale n t 0):ℂ)

theorem multiplier_ne (n : ℕ) (ht : 0 < t) : multiplier n t ≠ 0 := by
  apply mul_ne_zero (inverse_nonzero n)
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (prod_pos fun _ _ => inv_pos.mpr (exp_pos _)) (DualHeat.scale_pos _ ht _)).ne'

theorem identify (hf : Matches f a) (ht : 0 < t) :
    (interpolated a t 0).det = multiplier n t * (f.eval t 0:ℂ) := by
  rw [interpolated,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,ordinary_det hf ht,multiplier]
  simp only [mul_zero,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_inv]
  ring

theorem leading_nonzero (m r : ℕ) (hr : rotor y ≠ 1) :
    (leading (sites m y r)).det ≠ 0 := by
  let a := sites m y r
  rw [← Matrix.det_transpose]
  intro he
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let x (i : ℕ) := if hi : i < m+r then v ⟨i,hi⟩ else 0
  have hx (j : Fin (m+r)) : momentAt (m+r-1) (m+r) x (a.y j) (a.r j) = 0 := by
    rw [momentAt,← Fin.sum_univ_eq_sum_range]
    have hh := congrFun hz j
    rw [Matrix.mulVec_apply,dotProduct] at hh
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun i _ => ?_
    simp only [x,dif_pos i.isLt]
    rfl
  have ha : Vanish (m+r-1) (m+r) x 0 m := by
    intro k hk
    obtain ⟨j,hy,hk'⟩ := covers_zero m r y k hk
    rw [← hy,← hk']
    exact hx j
  have hb : Vanish (m+r-1) (m+r) x y r := by
    intro k hk
    obtain ⟨j,hy,hk'⟩ := covers_turn m r y k hk
    simpa only [a,hy,hk'] using hx j
  apply hv
  funext i
  have hi := two_sites hr ha hb i.val i.isLt
  rw [show x i.val = v i by simp [x]] at hi
  exact hi

end SlopeLimit

end
end HeatKernel.FirstFoot
