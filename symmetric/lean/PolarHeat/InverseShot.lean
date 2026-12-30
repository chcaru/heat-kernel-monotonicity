/-
Invert the two-point map near the diagonal and prove positivity of the pullback.
-/
import PolarHeat.ZeroShotMetric


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}

namespace Shot

variable {P : E × E → E} {G : E × E → Form E}

def paired (P : E × E → E) (q : E × E) := (q.1,P q)

theorem nearby (he : pull g P (x,0) = innerSL ℝ)
    (hp : ∀ᶠ q in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ P q ∧ Positive (g (P q))) :
    (∃ L, LocalInverse (paired P) L (x,0)) ∧
      ∀ᶠ q in 𝓝 (x,(0:E)), Positive (pull g P q) := by
  have hs : ∀ᶠ q in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ (paired P) q :=
    hp.mono fun _ h => contDiffAt_fst.prodMk h.1
  let D := fderiv ℝ (paired P) (x,0)
  have hi : Function.Injective D.toLinearMap := injective_pair he hp.self_of_nhds.1
  let e := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hi rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt (paired P) (e : (E × E) →L[ℝ] (E × E)) (x,0) :=
    (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine ⟨inverse_exists hs hd,?_⟩
  filter_upwards [nearby_invertible hs hd,hp] with q heq hq
  obtain ⟨e',he'⟩ := heq
  refine ⟨fun u w => hq.2.symm _ _,fun v hv => hq.2.pos _ ?_⟩
  intro hz
  have hD := he'.unique ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk
    (hq.1.differentiableAt (by simp)).hasFDerivAt)
  have hm : e' (0,v) = 0 := (DFunLike.congr_fun hD (0,v)).trans (Prod.ext rfl hz)
  exact hv (congrArg Prod.snd (e'.injective (hm.trans (map_zero e').symm)))
end Shot
end
end PolarHeat.Geometry
