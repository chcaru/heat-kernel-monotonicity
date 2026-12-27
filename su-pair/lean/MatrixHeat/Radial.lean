/-
The radial identity for complex cyclic functions. Separate the
real and imaginary parts before applying the real class identity.
-/
import MatrixHeat.Adjoint
import MatrixHeat.Linearity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Torus Geometric Lattice

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {G : Mat n → ℂ}

theorem Cyclic.class_eq (h : Cyclic G) (U : unitary (Mat n)) {M N : Mat n}
    (he : M * (U:Mat n) = (U:Mat n) * N) : G M = G N := by
  have hm : M = turn U N := by
    change M = (U:Mat n) * N * star (U:Mat n)
    rw [← he,mul_assoc,U.property.2,mul_one]
  rw [hm,h.invariant]

theorem Cyclic.component (hc : Cyclic G) (h : ContDiff ℝ 2 G) (L : ℂ →L[ℝ] ℝ) :
    Extension (fun g : SU n => L (G g.val)) (fun M => (L (G M):ℂ)) := by
  exact ⟨Complex.ofRealCLM.contDiff.comp (L.contDiff.comp h),fun _ => rfl,
    fun _ _ U e => congrArg L (hc.class_eq U e)⟩

theorem Cyclic.radial (hc : Cyclic G) (h : ContDiff ℝ 2 G) (b : Fin n) (x : Vec n) :
    Torus.radial (fun y => angular b G y * den b y) x =
      Geometric.laplace b G (point (chart b x)) * den b x := by
  let A := fun M => (↑(G M).re : ℂ)
  let B := fun M => (↑(G M).im : ℂ)
  have ha : Extension (fun g : SU n => (G g.val).re) A := hc.component h Complex.reCLM
  have hb : Extension (fun g : SU n => (G g.val).im) B := hc.component h Complex.imCLM
  have hG : G = fun M => A M + Complex.I * B M := by
    funext M
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have he : (fun y => angular b G y * den b y) =
      fun y => angular b A y * den b y + Complex.I * (angular b B y * den b y) := by
    funext y
    simp only [angular]
    rw [congrFun hG,add_mul,mul_assoc]
  rw [he,radial_lin ((angular_smooth b ha.smooth).mul (den_smooth b))
      ((angular_smooth b hb.smooth).mul (den_smooth b)),radial_identity b ha,
      radial_identity b hb,hG,laplace_lin b ha.smooth hb.smooth,add_mul,mul_assoc]

theorem diagonal_extension (hn : 0 < n) {f g : Vec n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ v, ∑ i, v i = 0 → f v * Weyl.delta v = g v * Weyl.delta v)
    (hu : ∑ i, u i = 0) : f u = g u := by
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto u).comp (slide_limit u))
    ((hg.tendsto u).comp (slide_limit u)) ?_
  filter_upwards [(shifted_limit u (staircase n)).eventually
    (eventually_ne_nhds (denominator_ne hu)),self_mem_nhdsWithin] with e he' hen
  have hz : e ≠ 0 := hen
  have hd : Weyl.delta (Weyl.slide u e) ≠ 0 := by
    rw [Weyl.delta,slide_det]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz)) he'
  exact mul_right_cancel₀ hd (he _ (slide_sum hn hu e))

end
end HeatKernel.FirstFoot.MatrixHeat
