/-
An exact cutoff residual, split into an annular and a regular part.
-/
import PolarHeat.LocalizedCone
import PolarHeat.FaceDefect

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace LocalData
variable (m : LocalData R G q d)

def ann (u s : ℝ) (x : V) :=
  m.a.B d u s x * fderiv ℝ m.χ x (x - s • d) -
    u * (m.a.B d u s x * m.lap x + 2 * fderiv ℝ (m.a.B d u s) x (gradV m.χ x))

def err (u s : ℝ) (x : V) :=
  m.ann u s x / u - u^2 * m.χ x * m.a.rest d (s,x)

lemma ann_local (hx : m.χ =ᶠ[𝓝 x] fun _ => t) (u s : ℝ) : m.ann u s x = 0 := by
  simp [ann,m.lap_local hx,gradV,hx.fderiv_eq]

lemma err_out (hx : x ∉ tsupport m.χ) (u s : ℝ) : m.err u s x = 0 := by
  have he : m.χ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [err,m.ann_local he,show m.χ x = 0 from he.eq_of_nhds]
  ring

lemma poly : ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => m.a.B d p.1 p.2.1 p.2.2) := by
  obtain ⟨h,k,_⟩ := m.a.transport m.flow.central m.flow.weyl m.line
  exact (contDiff_const.add (contDiff_fst.mul (h.smooth.comp contDiff_snd))).add
    ((contDiff_fst.pow _).mul (k.smooth.comp contDiff_snd))

lemma tail : ContDiff ℝ ∞ (m.a.rest d) :=
  (m.a.transport m.flow.central m.flow.weyl m.line).2.2.smooth

lemma ann_reg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => m.ann p.1 p.2.1 p.2.2) := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ m.χ) :=
    m.cut.smooth.fderiv_right (by simp)
  have hv : ContDiff ℝ ∞ (gradV m.χ) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp hc
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × V => p.2.2 :=
    contDiff_snd.comp contDiff_snd
  have hk : ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => fderiv ℝ (m.a.B d p.1 p.2.1) p.2.2) :=
    ContDiff.fderiv (f := fun p : ℝ × ℝ × V => m.a.B d p.1 p.2.1)
      (m.poly.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk contDiff_snd))) hx (by simp)
  exact (m.poly.mul ((hc.comp hx).clm_apply
    (hx.sub ((contDiff_fst.comp contDiff_snd).smul contDiff_const)))).sub (contDiff_fst.mul
      ((m.poly.mul (m.lap_smooth.comp hx)).add
      (contDiff_const.mul (hk.clm_apply (hv.comp hx)))))

lemma err_reg (u : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × V => m.err u p.1 p.2) :=
  ((m.ann_reg.comp (contDiff_const.prodMk contDiff_id)).div_const u).sub
    ((contDiff_const.mul (m.cut.smooth.comp contDiff_snd)).mul m.tail)

lemma kernel_gradient (u s : ℝ) (x : V) :
    fderiv ℝ (m.a.kernel d u s) x (gradV m.χ x) =
      Y R q d u s x * (fderiv ℝ (m.a.B d u s) x (gradV m.χ x) -
        m.a.B d u s x * fderiv ℝ m.χ x (x-s • d) / (2*u)) := by
  unfold Gauge.kernel
  rw [fixed_mul ((Y_smooth _ _ _ _ _).differentiable (by simp) _)
      ((m.a.B_reg m.flow.central m.flow.weyl m.line u s).differentiable (by simp) _),
    Y_first,real_inner_comm (gradV m.χ x) _,gradV_inner]
  ring

def test (u s : ℝ) (x : V) := m.a.kernel d u s x * m.χ x

lemma test_reg (u s : ℝ) : ContDiff ℝ ∞ (m.test u s) :=
  (m.a.kernel_reg m.flow.central m.flow.weyl m.line u s).mul m.cut.smooth

lemma test_time (hx : Free R q x) (hu : 0 < u) (s : ℝ) :
    HasDerivAt (fun v => m.test v s x)
      (rationalOp R q (m.test u s) x + m.a.potential x * m.test u s x +
        Y R q d u s x * m.err u s x) u := by
  convert! (m.a.kernel_time m.flow.central m.flow.weyl m.line hx s hu).mul_const
    (m.χ x) using 1
  unfold test
  rw [rational_mul ((m.a.kernel_reg m.flow.central m.flow.weyl m.line _ _).contDiffAt.of_le
    (by decide)) (m.cut.smooth.contDiffAt.of_le (by decide)),m.kernel_gradient,← m.lap_free hx]
  unfold Gauge.kernel err ann
  field_simp
  ring
end LocalData
end
end PolarHeat.Stratum
