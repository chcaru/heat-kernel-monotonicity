/-
Terminal majorization, including the sharp uniqueness conclusion at equal ends.
-/
import FirstFoot.CoolMajor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n k : ℕ} {X Y : Trajectory n} {u v : ℤ → ℝ} {t : ℝ}

theorem End.majorization (hx : End X u) (hy : End Y v) (ht : 0 < t)
    {I : Finset ℕ} (hi : I ∈ sets n k) :
    ∃ J ∈ sets n k, block n (X.X t) (Y.X t) I/t ≤
      block n u v J * exp (-2*q n*(ct t-1)) := by
  by_contra! h
  have he : ∀ᶠ R in atTop, ∀ J ∈ sets n k,
      block n (X.X R) (Y.X R) J/R * exp (-2*q n*(ct t-ct R)) <
        block n (X.X t) (Y.X t) I/t := by
    apply (sets n k).eventually_all.mpr
    intro J hj
    have h1 := hx.block_limit hy (mem_powersetCard.mp hj).1
    have h2 := (continuous_exp.tendsto _).comp ((ct_limit.const_sub (ct t)).const_mul (-2*q n))
    exact (h1.mul h2).eventually (eventually_lt_nhds (h J hj))
  obtain ⟨R,hR,hh⟩ := ((eventually_ge_atTop t).and he).exists
  obtain ⟨J,hj,hb⟩ := Cooling.majorization X Y ht hR hi
  exact hb.not_gt (hh J hj)

theorem End.center_eq (hx : End X u) (ht : 0 < t) :
    sumX X t/t = ∑ i ∈ range n, u i := by
  have he : Tendsto (fun s => sumX X s/s) atTop (𝓝 (∑ i ∈ range n, u i)) := by
    simpa only [sumX,← sum_div] using
      tendsto_finsetSum (f := fun i : ℕ => fun s => X.X s i/s) (range n) hx
  rw [sum_eq X ht]
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds he
    ((eventually_gt_atTop 0).mono fun _ hs => (sum_eq X hs).symm)

theorem End.le (hx : End X u) (hy : End Y u) (ht : 0 < t) (i : ℤ) : X.X t i ≤ Y.X t i := by
  have hn := (X.row t ht).degree_pos ht
  have hp := mem_Ico.mp (mod_mem (k := i) hn)
  let j := (i%n).toNat
  have hj : {j} ∈ sets n 1 := mem_powersetCard.mpr ⟨singleton_subset_iff.mpr
    (mem_range.mpr (by unfold j; omega)),card_singleton _⟩
  have hz : mean n (X.X t) (Y.X t) = 0 := by
    have he := (div_left_inj' ht.ne').mp ((hx.center_eq ht).trans (hy.center_eq ht).symm)
    unfold sumX at he
    rw [mean]
    simp only [diff,sum_sub_distrib,he,sub_self,zero_div]
  obtain ⟨J,_,hh⟩ := hx.majorization hy ht hj
  have h0 : block n u u J = 0 := by simp [block,dev,diff,mean]
  rw [h0,zero_mul,div_le_iff₀ ht,zero_mul,block,sum_singleton,dev,hz,sub_zero,
    show (j:ℤ) = i%n by exact Int.toNat_of_nonneg hp.1,
    ← period (X.row t ht) (Y.row t ht)] at hh
  exact sub_nonpos.mp hh

theorem End.unique (hx : End X u) (hy : End Y u) (ht : 0 < t) : X.X t = Y.X t :=
  funext fun i => le_antisymm (hx.le hy ht i) (hy.le hx ht i)

end Cooling

end
end HeatKernel.FirstFoot
