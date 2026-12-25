/-
From centered majorization to entrywise comparison for ordered terminal data.
-/
import FirstFoot.SlopePeriod

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

open Cooling
variable {n : ℕ} {X Y : Trajectory n} {u v : Coeff} {t : ℝ}

theorem center (hx : End X u) (hy : End Y v) (ht : 0 < t) :
    Cooling.mean n (X.X t) (Y.X t) / t = Cooling.mean n u v := by
  have h1 := hx.center_eq ht
  have h2 := hy.center_eq ht
  unfold sumX at h1 h2
  simp only [Cooling.mean,Cooling.diff,sum_sub_distrib]
  rw [div_right_comm,sub_div,h1,h2]

theorem damped (n : ℕ) (ht : 0 < t) :
    exp (-2*q n*(Cooling.ct t-1)) < 1 ∨ n = 0 := by
  by_cases hn : n = 0
  · exact Or.inr hn
  have hp : 1 < Cooling.ct t := by
    rw [Cooling.ct_eq,lt_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht)))]
    linarith only [exp_pos (-t)]
  left
  have hq : 0 < q n := by unfold q; positivity
  exact exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by exact mul_neg_of_neg_of_pos (by norm_num) hq) (sub_pos.mpr hp))

theorem entry (hx : End X u) (hy : End Y v) (ht : 0 < t)
    (ho : ∀ j ∈ range n, u j ≤ v j) (i : ℤ) :
    (X.X t i - Y.X t i)/t ≤ Cooling.mean n u v * (1-exp (-2*q n*(Cooling.ct t-1))) := by
  have hn := (X.row t ht).degree_pos ht
  have hp := mem_Ico.mp (mod_mem (k := i) hn)
  let j := (i%n).toNat
  have hj : {j} ∈ sets n 1 := mem_powersetCard.mpr ⟨singleton_subset_iff.mpr
    (mem_range.mpr (by unfold j; omega)),card_singleton _⟩
  obtain ⟨J,hJ,hh⟩ := hx.majorization hy ht hj
  obtain ⟨k,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hJ).2
  have hk := ho k (singleton_subset_iff.mp (mem_powersetCard.mp hJ).1)
  rw [block,sum_singleton,dev,show (j:ℤ) = i%n from Int.toNat_of_nonneg hp.1,
    ← Cooling.period (X.row t ht) (Y.row t ht),sub_div,center hx hy ht,
    block,sum_singleton,dev,Cooling.diff,Cooling.diff] at hh
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk)
    (exp_pos (-2*q n*(Cooling.ct t-1))).le]

theorem ordered (hx : End X u) (hy : End Y v) (ht : 0 < t)
    (ho : ∀ j ∈ range n, u j ≤ v j) (i : ℤ) : X.X t i ≤ Y.X t i := by
  have hc : Cooling.mean n u v ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun j hj => sub_nonpos.mpr (ho j hj))
      (Nat.cast_nonneg _)
  have hd := (damped n ht).resolve_right ((X.row t ht).degree_pos ht).ne'
  have he := (entry hx hy ht ho i).trans
    (mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hd.le))
  rwa [div_le_iff₀ ht,zero_mul,sub_nonpos] at he

end SlopeLimit

end
end HeatKernel.FirstFoot
