/-
The implicit equation for an exact finite displacement in translated tangent coordinates.
-/
import ClassicalGroups.TensorCovariance

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

structure Fields where
  q : E → Co V
  B : E → Co V →L[ℝ] Co V
  M : E → Co V →L[ℝ] V
  R : ℝ × E × V → V →L[ℝ] Co V
  sq : ContDiff ℝ ∞ q
  sB : ContDiff ℝ ∞ B
  sM : ContDiff ℝ ∞ M
  sR : ContDiff ℝ ∞ R
  eq : ∀ g x, x ∈ S.K → q (S.a.act g x) = S.b.dual.act g (q x)
  eB : ∀ g x, B (S.a.act g x) = (S.b.dual.hom S.b.dual).act g (B x)
  eM : ∀ g x, M (S.a.act g x) = (S.b.dual.hom S.b).act g (M x)
  eR : ∀ g t x v, x ∈ S.K → R (t,S.a.act g x,S.b.act g v) =
    (S.b.hom S.b.dual).act g (R (t,x,v))

namespace Fields

variable {S} (D : S.Fields)

def rhs [FiniteDimensional ℝ V] (z : ℝ × E × (Co V →L[ℝ] V)) : Co V →L[ℝ] V :=
  let A := D.M z.2.1 + z.2.2
  let u := z.1 • A (D.q z.2.1)
  Neg.neg (cross A (D.B z.2.1 + (D.R (z.1,z.2.1,u)).comp A))

theorem equivariant [FiniteDimensional ℝ V] (g : G) (t : ℝ) (x : E) (Y : Co V →L[ℝ] V)
    (hx : x ∈ S.K) : D.rhs (t,S.a.act g x,(S.b.dual.hom S.b).act g Y) =
      (S.b.dual.hom S.b).act g (D.rhs (t,x,Y)) := by
  dsimp only [rhs]
  rw [D.eM,← map_add,D.eq _ _ hx,Rep.hom_apply,← map_smul,D.eR _ _ _ _ hx,D.eB,
    Rep.hom_comp,← map_add,Rep.cross_act,map_neg]


theorem smooth_rhs [FiniteDimensional ℝ V] : ContDiff ℝ ∞ D.rhs := by
  let A := fun z : ℝ × E × (Co V →L[ℝ] V) => D.M z.2.1 + z.2.2
  have ha : ContDiff ℝ ∞ A := (D.sM.comp contDiff_snd.fst).add contDiff_snd.snd
  have hu : ContDiff ℝ ∞ (fun z => z.1 • A z (D.q z.2.1)) :=
    contDiff_fst.smul (ha.clm_apply (D.sq.comp contDiff_snd.fst))
  exact (cross_smooth.comp (ha.prodMk ((D.sB.comp contDiff_snd.fst).add
    ((D.sR.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk hu))).clm_comp ha)))).neg

end Fields

end Scene
end
end HeatKernel.ClassicalGroups.Matching
