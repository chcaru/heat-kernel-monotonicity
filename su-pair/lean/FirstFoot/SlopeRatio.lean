/-
A strict quantitative bound on the logarithmic derivative of every coefficient ratio.
-/
import FirstFoot.SlopeTilt

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y z : ℝ} {i j : ℤ}

theorem coefficient_order (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : z < 1) (hz : y ≤ z) :
    Below (stretch (driftRate (m+1) t*(z-y)) (middle m ht z)) (middle m ht y) := by
  obtain ⟨X,hX⟩ := Mixed.product_exists hm hy (hz.trans_lt hu)
  obtain ⟨Z,hZ⟩ := Mixed.product_exists hm (hy.trans_le hz) hu
  obtain ⟨a,ha,he⟩ := hX t ht
  obtain ⟨b,hb,hf⟩ := hZ t ht
  have h := product_order (X.tail ht) (Z.tail ht) (shift hm ht hX hZ hy hu hz)
  rw [middle,middle,he,hf]
  rw [show stretch (driftRate (m+1) t*(z-y)) (b • ((Z.tail ht).law 0).mass) =
      b • stretch (driftRate (m+1) t*(z-y)) ((Z.tail ht).law 0).mass by
        funext k; simp only [stretch,Pi.smul_apply,smul_eq_mul]; ring]
  exact scale_order h hb ha

theorem difference_bound (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : z < 1)
    (hz : y ≤ z) (hij : i < j) :
    (j-i:ℝ)*driftRate (m+1) t*(z-y) ≤
      (log (Edge.coeff m t z i) - log (Edge.coeff m t z j)) -
      (log (Edge.coeff m t y i) - log (Edge.coeff m t y j)) := by
  have h := coefficient_order hm ht hy hu hz (i-1) (j-1) (by omega)
  simp only [stretch,← Edge.coeff_eq m ht,sub_add_cancel] at h
  have hp := Edge.coeff_pos hm ht hy (hz.trans_lt hu)
  have hq := Edge.coeff_pos hm ht (hy.trans_le hz) hu
  have he := Real.log_le_log (mul_pos (mul_pos (exp_pos _) (hq j)) (hp i)) h
  rw [Real.log_mul (mul_pos (exp_pos _) (hq j)).ne' (hp i).ne',
      Real.log_mul (mul_pos (exp_pos _) (hq i)).ne' (hp j).ne',
      Real.log_mul (exp_pos _).ne' (hq j).ne',Real.log_mul (exp_pos _).ne' (hq i).ne',
      Real.log_exp,Real.log_exp,Int.cast_sub,Int.cast_sub,Int.cast_one] at he
  linarith only [he]

theorem level_bound (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hij : i < j) :
    (j-i:ℝ)*driftRate (m+1) t ≤ level m t y i - level m t y j := by
  have hd := (level_deriv hm ht hy hu i).fun_sub (level_deriv hm ht hy hu j)
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE y))
  filter_upwards [Ioo_mem_nhdsGT hu] with z hz
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hz.1)]
  exact difference_bound hm ht hy hz.2 hz.1.le hij

end SlopeLimit

end
end HeatKernel.FirstFoot
