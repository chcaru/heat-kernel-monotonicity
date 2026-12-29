/-
Gaussian moments for a possibly non-symmetric homogeneous cone with translated test functions.
-/
import PolarHeat.WeightStein

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}

open MeasureTheory

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {P : Patch V X} {W : V → ℝ} {ρ : ℝ}


lemma ConeMeasure.moments [CompactSpace X] (h : ConeMeasure P μ W ρ)
    (hy : Extension P ρ) : P.MomentIdentities := by
  intro t u hu ht
  obtain ⟨g,hg,hs,hp,he,hd⟩ := hy (t-u) (by linarith)
  let b : V → ℝ := bell u (P.normalization u)
  have hb : ContDiff ℝ ∞ b := smooth_bell _ _
  have hf : ContDiff ℝ ∞ (b*g) := hb.mul hg
  have hr : Supported ρ (b*g) := fun y e => by simp [hs _ e]
  have hw : ∀ y, 0 ≤ (b*g) y := fun y =>
    mul_nonneg (mul_pos (P.positive _ hu) (exp_pos _)).le (hp _)
  have hv (x : X) (v : V) : D v (b*g) (P.y x) =
      P.gaussian u x * ⟪v,P.grad (t-u) x⟫ - 1/(2*u) * (⟪P.y x,v⟫ * (P.slice t u).mass x) := by
    rw [product_D hb hg,hd,P.mass,he]
    change D v (bell _ _) _ * _ + b (P.y x) * _ =
      b (P.y x) * _ - _ * (_ * (b (P.y x) * _))
    rw [bell_D,real_inner_comm v]
    unfold b
    ring
  have hm : P.restrictTo (b*g) hf.continuous = (P.slice t u).mass := by
    ext x
    rw [P.mass,he]
    rfl
  constructor
  · have hz := h.flat hf hr (G := (P.slice t u).tangent -
        (1/(2*u)) • P.coords.linear (P.slice t u)) fun x => by rw [hv];rfl
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  · have hz := h.radial hf hr (G := (P.slice t u).radial -
        (1/(2*u)) • (P.coords.yy * (P.slice t u).mass)) fun x => by
      rw [hv,real_inner_self_eq_norm_sq];rfl
    rw [map_sub,map_smul,smul_eq_mul,hm] at hz
    linarith only [hz]
  · have hz := h.one_sided hf hr (G := (P.slice t u).pole -
        (1/(2*u)) • (P.coords.yq * (P.slice t u).mass)) (fun x => by rw [hv];rfl) hw
    rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at hz
end
end PolarHeat.Face
