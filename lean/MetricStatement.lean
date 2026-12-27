/-
Read geometry and coefficients for the Riemannian structure and the
local tensor. The equation is entirely intrinsic and is given by the
coordinate divergence formula in laplacian. The measure is normalized
Haar. Theorems main and any_solution require no symmetry or sign
hypothesis. The distance used in main is mathlib's intrinsic one.
-/
import MetricHeat

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open HeatKernel.FirstFoot.MatrixHeat HeatKernel.FirstFoot.MetricHeat
open MeasureTheory Finset Filter Real Bundle Manifold
open scoped Topology Matrix.Norms.L2Operator ContDiff Manifold InnerProductSpace

namespace MetricStatement
noncomputable section

variable {n d : ℕ} {B : Fin d → Mat n} {t : ℝ}

theorem basis (hn : 0 < n) : ∃ B : Fin (n^2-1) → Mat n, Axes B :=
  coordinates_exist hn

theorem geometry (h : Axes B) :
    letI := h.atlasData
    letI := h.bundle
    letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
    LieGroup 𝓘(ℝ,Params d) ∞ (SU n) ∧
    IsRiemannianManifold 𝓘(ℝ,Params d) (SU n) ∧
    ∀ a : SU n, h.preserves (fun g => a*g) ∧ h.preserves (fun g => g*a) :=
  ⟨h.lie,h.compatible,fun a => ⟨h.left a,h.right a⟩⟩

theorem trace_metric (h : Axes B) (g : SU n) :
    letI := h.atlasData
    letI := h.bundle
    let D : TangentSpace 𝓘(ℝ,Params d) g → Mat n :=
      fun v => mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun a : SU n => a.val) g v
    ∀ v w : TangentSpace 𝓘(ℝ,Params d) g,
      ⟪v,w⟫_ℝ = (star (D v) * D w).trace.re :=
  h.inner g

theorem coefficients (h : Axes B) (g : SU n) (x : Params d)
    (hx : x ∈ (h.coordChart g).target) :
    letI := h.atlasData
    letI := h.bundle
    let D := mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Params d) (h.patch g) x
    (h.patch g x).val = g.val * NormedSpace.exp (∑ i, x i • B i) ∧
    (h.metric g x).PosDef ∧ h.metric g 0 = 1 ∧
      ∀ i j, h.metric g x i j = ⟪D (direction i),D (direction j)⟫_ℝ :=
  ⟨h.patch_val g x,h.metric_posDef g hx,h.metric_center g,h.metric_eq g x⟩

theorem laplacian (h : Axes B) (g : SU n) (f : SU n → ℝ) :
    let G := h.metric g
    let F := fun x => f (h.patch g x)
    h.beltrami f g = (√(G 0).det)⁻¹ *
      ∑ i, deriv (fun r : ℝ =>
        let x := r • direction i
        ∑ j, √(G x).det * (G x)⁻¹ i j * fderiv ℝ F x (direction j)) 0 :=
  rfl

theorem sum_of_squares (hn : 0 < n) (h : Axes B) {f : SU n → ℝ}
    {ι : Type} [Fintype ι] {Y : ι → Mat n} (hY : Frame Y) (g : SU n) :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) 2 f →
    h.beltrami f g = (∑ i, iteratedDeriv 2 (fun r : ℝ =>
      (f (g * ray (Y i) (hY.tangent i).path r) : ℂ)) 0).re :=
  fun hf => h.all_frames hn ((h.regular_atlas f).mpr hf) hY g

theorem equation (hn : 0 < n) (h : Axes B) (a : SU n) (K : ℝ → SU n → ℝ) :
    letI := h.atlasData
    Kernel hn h a K ↔
    (∀ t, 0 < t → ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) 2 (K t)) ∧
    ContinuousOn (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × SU n => h.beltrami (K p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∀ t, 0 < t → ∀ g, HasDerivAt (fun s => K s g) (h.beltrami (K t) g) t) ∧
    ∀ f : SU n → ℝ, Continuous f →
      Tendsto (fun t => ∫ g, K t g * f g ∂haar hn) (𝓝[>] 0) (𝓝 (f a)) :=
  ⟨fun hk => ⟨fun _ ht => (h.regular_atlas _).mp (hk.spatial _ ht),
    hk.joint,hk.operator,hk.equation,hk.source⟩,
    fun ⟨hr,hc,ho,he,hs⟩ => ⟨fun _ ht => (h.regular_atlas _).mpr (hr _ ht),hc,ho,he,hs⟩⟩

theorem independent (hn : 0 < n) (h : Axes B)
    {e : ℕ} {C : Fin e → Mat n} (k : Axes C) (a : SU n) (K : ℝ → SU n → ℝ) :
    Kernel hn h a K ↔ Kernel hn k a K :=
  ⟨fun hk => hk.independent k,fun hk => hk.independent h⟩

theorem any_solution (hn : 4 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n)
    {K : ℝ → SU n → ℝ} (hk : Kernel (by omega : 0 < n) h a K) :
    ¬ Decreasing h a (K t) :=
  MetricHeat.failure hn h ht a hk

theorem lengths (h : Axes B) (a : SU n) {X : Mat n} (hX : PathInGroup X) (hT : Tangent X)
    (hm : Minimizing X) (hp : 0 < cost X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ √(cost X)) :
    letI := h.atlasData
    letI := h.bundle
    let γ := arc a X hX
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) γ r 1‖ₑ = 1 ∧
    pathELength 𝓘(ℝ,Params d) γ r s = ENNReal.ofReal (s-r) ∧
    riemannianEDist 𝓘(ℝ,Params d) (γ r) (γ s) = ENNReal.ofReal (s-r) :=
  ⟨h.speedArc a hX hT hp r,h.arcLength a hX hT hp r s,h.arcEDist a hX hT hm hp hr hrs hs⟩

/-- No hypotheses on the geometry, the kernel or the test pole. -/
theorem main (hn : 4 ≤ n) (ht : 0 < t) :
    ∃ (B : Fin (n^2-1) → Mat n) (h : Axes B),
    let hn' : 0 < n := by omega
    (∀ a, Kernel hn' h a (fun s => heat s a) ∧
      ∀ K, Kernel hn' h a K → ∀ s, 0 < s → K s = heat s a) ∧
    ∃ (X : Mat n) (hX : PathInGroup X),
      let R := √((-(X*X).trace).re)
      star X = -X ∧ X.trace = 0 ∧ 0 < R ∧
      ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ a : SU n,
        letI := h.atlasData
        letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
        let γ := fun r => a * ray X hX (r/R)
        let k := fun r => heat t a (γ r)
        γ 0 = a ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params (n^2-1)) ∞ γ ∧
        Isometry (fun r : Set.Icc (0:ℝ) R => γ r.val) ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ R → h.space.dist (γ r) (γ s) = s-r) ∧
        (∀ s ∈ Set.Ioo b R, 0 < deriv k s) ∧ StrictMonoOn k (Set.Ioo b R) := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  obtain ⟨X,hX,hT,hc,b,hb,hr⟩ := MetricHeat.rise hn h ht
  refine ⟨B,h,fun a => ⟨intrinsic_heat hp h a,fun _ hk _ hs => hk.unique hs⟩,
    X,hX,hT.1,hT.2,sqrt_pos_of_pos hc,b,hb,fun a => ?_⟩
  obtain ⟨h0,⟨hs,hi⟩,hd,hk,hk'⟩ := hr a
  exact ⟨h0,hs,hi,hd,hk,hk'⟩

#print axioms basis
#print axioms geometry
#print axioms trace_metric
#print axioms coefficients
#print axioms laplacian
#print axioms sum_of_squares
#print axioms equation
#print axioms independent
#print axioms any_solution
#print axioms lengths
#print axioms main

end
end MetricStatement
