/-
Product rule and scalar exponential rule for the Laplace operator of a metric.
-/
import PolarHeat.MetricContraction
import PolarHeat.LocalSecond

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real

lemma dual_basis (L : E →L[ℝ] ℝ) :
    ∑ i, L (stdOrthonormalBasis ℝ E i) • innerSL ℝ (stdOrthonormalBasis ℝ E i) = L := by
  ext w
  simpa only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    innerSL_apply_apply,map_sum,map_smul,mul_comm] using
      congrArg L ((stdOrthonormalBasis ℝ E).sum_repr' w)

lemma cross_sum (G : Form E) (L P : E →L[ℝ] ℝ) :
    ∑ i, L (stdOrthonormalBasis ℝ E i) *
      P (G.inverse (innerSL ℝ (stdOrthonormalBasis ℝ E i))) = P (G.inverse L) := by
  simpa only [map_sum,map_smul,smul_eq_mul] using
    congrArg (fun c => P (G.inverse c)) (dual_basis L)

lemma Positive.dual_symm (hG : Positive G) (L P : E →L[ℝ] ℝ) :
    P (G.inverse L) = L (G.inverse P) := by
  have hh (d : E →L[ℝ] ℝ) : G (G.inverse d) = d := DFunLike.congr_fun hG.invertible.self_comp_inverse d
  have he := hG.symm (G.inverse P) (G.inverse L)
  rw [hh,hh] at he
  exact he

omit [FiniteDimensional ℝ E] in
lemma cov_exp (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    cov g (fun y => exp (f y)) x v w =
      exp (f x) * (cov g f x v w + fderiv ℝ f x v * fderiv ℝ f x w) := by
  simp only [cov_apply,second_exp hf,first_exp (hf.differentiableAt (by decide)),map_smul,
    _root_.smul_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
lemma cov_prod (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (v w : E) :
    cov g (fun y => f y * u y) x v w = f x * cov g u x v w + u x * cov g f x v w +
      fderiv ℝ f x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ f x w := by
  have he : fderiv ℝ (fun y => f y * u y) x =
      f x • fderiv ℝ u x + u x • fderiv ℝ f x :=
    ((hf.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hu.differentiableAt (by decide)).hasFDerivAt).fderiv
  simp only [cov_apply,second_product hf hu,he,map_add,map_smul,_root_.smul_apply,
    _root_.add_apply,smul_eq_mul]
  ring

theorem delta_exp (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) :
    delta g (fun y => exp (f y)) x =
      exp (f x) * (delta g f x + fderiv ℝ f x ((g x).inverse (fderiv ℝ f x))) := by
  simp only [delta,pair,cov_exp g hf,← Finset.mul_sum,Finset.sum_add_distrib,cross_sum]

theorem delta_prod (hp : Positive (g x)) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) :
    delta g (fun y => f y * u y) x = f x * delta g u x + u x * delta g f x +
      2 * fderiv ℝ u x ((g x).inverse (fderiv ℝ f x)) := by
  simp only [delta,pair,cov_prod g hf hu,Finset.sum_add_distrib,← Finset.mul_sum,cross_sum]
  rw [hp.dual_symm (fderiv ℝ u x)]
  ring
end
end PolarHeat.Geometry
