/-
Existence of the integrable winding law from the signed coefficient data.
-/
import FirstFoot.PinnedOrder
import FirstFoot.TiltCost
import FirstFoot.CdfLaw
import FirstFoot.SlideAdjacent

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

namespace Motion.MinorIdentity

variable {n m r : ℕ} {T : ℝ} {M : Motion n (slot+1)} {Y : Trajectory m} {Z : Trajectory r}
  {ht : 0 < T} {B g : ℤ → ℝ} {a : ℝ} (hw : M.MinorIdentity Y Z ht B a)
  (hg : Field signedBose (M.chart.X T) (correction g))
  (hv : ∀ i, M.chart.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
  (hd : ∀ i, 0 ≤ M.weights T B i)

include hw

theorem products (b : ℕ → ℝ) :
    Summable fun i => M.weights T B i * b (i%n).toNat := by
  have hn : 0 < n := by have := M.degree; omega
  obtain ⟨k,_,hk⟩ := exists_max_image (range n) (fun j => |b j|) (nonempty_range_iff.mpr hn.ne')
  refine Summable.of_norm_bounded (hw.total.summable.abs.mul_right |b k|) fun i => ?_
  rw [Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left (hk _ (mem_range.mpr ?_)) (abs_nonneg _)
  have := Int.emod_lt_of_pos i (show 0 < (n:ℤ) by omega)
  omega

theorem by_site (j : ℤ) :
    HasSum (fun i => M.weights T B i * tiltTerm (Y.X T) (M.chart.X T i) j)
      ((stepOne j-M.pinned Y ht B j)-M.eta Y Z ht a*(stepOne j-M.emptyAt Y Z ht j)) := by
  have he := (hw.total.mul_right (stepOne j)).sub (hw.cdf j)
  rw [show (stepOne j-M.pinned Y ht B j)-M.eta Y Z ht a*(stepOne j-M.emptyAt Y Z ht j) =
    (1-M.eta Y Z ht a)*stepOne j-(M.pinned Y ht B j-M.eta Y Z ht a*M.emptyAt Y Z ht j)
    by ring]
  exact he.congr_fun fun i => by rw [← vacancy_eq,mul_sub]

include hg hv

theorem integrable_tilts :
    Summable fun i => M.weights T B i * ((Y.row T ht).bits ht (M.chart.X T i)).mean := by
  have hp : Summable fun i => M.weights T B i * M.siteCost T g i := by
    refine (hw.products (fun j => M.siteCost T g j)).congr fun i => ?_
    have hn := M.degree
    rw [siteCost,siteCost,Int.toNat_of_nonneg (Int.emod_nonneg i (by omega : (n:ℤ) ≠ 0)),
      Int.emod_add_emod]
  have hs := ((hw.regular hg).summable.mul_left (((n:ℝ)-1)/n)).sub
    hp
  refine (hs.sub (hw.total.summable.mul_right M.splitCost)).congr fun i => ?_
  have ha := M.local_adjacent (h := fun k => (M.tilts Y ht k).mean) ht
    (by rw [← M.chart_X]; exact hg)
    (fun k => by rw [← M.chart_v]; exact hv k) i
  rw [tilts,OrderedLift.tilt,mean_shift,Int.cast_one,add_sub_cancel_right] at ha
  rw [ha]
  ring

theorem integrable : Summable (CDF.residual (M.pinned Y ht B)) := by
  have hs := tilt_family (Y.row T ht) ht hw.total.summable
    (hw.integrable_tilts hg hv)
  unfold Laurent.Family at hs
  have hv' := (M.vacancy_sum Y Z ht).summable.mul_left (M.eta Y Z ht a)
  refine (hs.prod_symm.prod.add hv').congr fun j => ?_
  exact (congrArg (· + M.eta Y Z ht a*(stepOne j-M.emptyAt Y Z ht j))
    (hw.by_site j).tsum_eq).trans (sub_add_cancel _ _)

def law (h : M.MinorIdentity Y Z ht B a)
    (h₁ : Field signedBose (M.chart.X T) (correction g))
    (h₂ : ∀ i, M.chart.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (h₃ : ∀ i, 0 ≤ M.weights T B i) : IntegerLaw :=
  CDF.law (h.strict h₃).monotone (h.integrable h₁ h₂)

include hd

theorem recover : (hw.law hg hv hd).cdf = M.pinned Y ht B :=
  CDF.recover _ _

theorem full : Full (hw.law hg hv hd) := by
  intro k
  exact sub_pos.mpr (hw.strict hd (show k-1 < k by omega))

end Motion.MinorIdentity

end
end HeatKernel.FirstFoot
