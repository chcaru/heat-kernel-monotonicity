/-
Uniqueness of the opposite point gives rigidity in the short two-step energy inequality.
-/
import PolarHeat.ShortComposition

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

namespace Normal

variable {q} (d : q.Normal) {a b c w : T} {t : ℝ} [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ T] in
theorem equal_steps (h : ‖a‖ + ‖b‖ < d.r)
    (he : ‖a‖^2 + ‖b‖^2 ≤ ‖d.mix a b‖^2 / 2) : a = b := by
  obtain ⟨-,he',hle,-⟩ := d.mixed h
  have hy : ‖d.mix a b‖^2 ≤ (‖a‖ + ‖b‖)^2 := by
    gcongr
  have hab : ‖a‖ = ‖b‖ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have ht : ‖d.mix a b‖ = 2*‖a‖ := by
    nlinarith [norm_nonneg (d.mix a b),norm_nonneg a,congrArg (· ^ 2) hab]
  have ha : ‖a‖ < d.r := by linarith [norm_nonneg b]
  have hb : ‖b‖ < d.r := by linarith [norm_nonneg a]
  have hn := (d.near (-a) (by rwa [norm_neg])).1
  rw [norm_neg] at hn
  have hx : dist (q.exp (-a)) (q.exp a) = 2*‖a‖ := by
    rw [q.sep,← q.translated (Commute.refl _),
      (d.near (a+a) ((norm_add_le ..).trans_lt (by linarith))).1,← two_smul ℝ,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hr : 2*dist q.o (q.exp (-a)) < q.sym.r := by linarith [d.le]
  have eq : q.exp a = q.exp b :=
    (q.sym.reverse _ _ _ hr ((d.near a ha).1.trans hn.symm) (hx.trans (by rw [hn]))).symm.trans
      (q.sym.reverse _ _ _ hr (by rw [(d.near b hb).1,hn,hab]) (by rw [← he',ht,hn]))
  exact d.inj ha hb (by rw [← q.image,← q.image,eq])

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
