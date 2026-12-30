/-
Descend the radial interpolation through a closed quotient map.
-/
import PolarHeat.InterpolationDomain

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
namespace Normal
variable {q} (d : q.Normal)

variable [CompactSpace X] [FiniteDimensional ℝ T]
include d

theorem interpolation : Nonempty (SmallMotion X) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall q.o).mp isCompact_univ.isBounded
  have hb (x : X) : dist q.o x ≤ r := by
    rw [dist_comm];exact hr (mem_univ x)
  let Z := Ball (T := T) r × Ball (T := T) (d.r/2)
  let f : Z → NearPair X (d.r/2) := fun z => d.ends z.1 z.2
  have hs : Surjective f := d.ends_onto hb
  choose g hg using hs
  let c := fun (z : Z) (s : I) => evalRay q z.1 z.2 s
  have h (a b : Z) (he : f a = f b) (s : I) : c a s = c b s := by
    apply d.stationary_ray (M.travel_mem _) (M.travel_mem _) _ _
      (d.half_short a.2) (d.half_short b.2)
    · rw [q.shift_pole,q.shift_pole]
      exact congrArg (fun z => z.val.1) he
    exact congrArg (fun z => z.val.2) he
  refine ⟨d.r/2,half_pos d.pos,fun z => c (g z.1) z.2,?_,?_,?_,?_⟩
  · let F : Z × I → NearPair X (d.r/2) × I := fun z => (f z.1,z.2)
    haveI : CompactSpace (Ball (T := T) r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
    haveI : CompactSpace (Ball (T := T) (d.r/2)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
    have hF : Continuous F := (d.continuous_ends.comp continuous_fst).prodMk continuous_snd
    have hq := hF.isClosedMap.isQuotientMap hF (fun z => ⟨(g z.1,z.2),Prod.ext (hg _) rfl⟩)
    apply hq.continuous_iff.mpr
    have hc : Continuous (fun z : Z × I => c z.1 z.2) :=
      (continuous_shift (q := q)).comp
        (continuous_fst.fst.subtype_val.prodMk (continuous_snd.subtype_val.smul
          continuous_fst.snd.subtype_val))
    exact hc.congr fun z => h _ _ (hg (f z.1)).symm _
  · intro z
    unfold c evalRay
    rw [show ((0:I):ℝ) = 0 from rfl,zero_smul,q.zero,q.shift_pole]
    exact congrArg (fun u => u.val.1) (hg z)
  · intro z
    unfold c evalRay
    rw [show ((1:I):ℝ) = 1 from rfl,one_smul]
    exact congrArg (fun u => u.val.2) (hg z)
  intro z he t
  have hz : q.exp (g z).1.val = z.val.1 := congrArg (fun u => u.val.1) (hg z)
  have hj : q.move (M.travel (g z).1) (q.exp (g z).2) = z.val.2 :=
    congrArg (fun u => u.val.2) (hg z)
  have h₀ : (g z).2.val = 0 := by
    apply norm_eq_zero.mp
    rw [← (d.near _ (d.half_short (g z).2)).1,← (q.move (M.travel (g z).1)).dist_eq,
      q.shift_pole,hz,hj,he,dist_self]
  unfold c evalRay
  rw [h₀,smul_zero,q.zero,q.shift_pole,hz]

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
