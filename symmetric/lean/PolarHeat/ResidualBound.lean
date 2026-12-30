/-
Power barriers are stable under uniform approximation of the forcing.
-/
import PolarHeat.ResidualClosure
import PolarHeat.PowerBarrier

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

theorem Residual.power (h : Residual E μ K t x f z)
    (hf : ∀ s ∈ Set.Ioo 0 t, Continuous (f s))
    (j : Trial E v g) (d : Initial μ K v B) (k : HeatKernel E μ K)
    (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ)
    (hv : ∀ s ∈ Set.Ioo 0 t, ∀ y, 0 ≤ v s y)
    (hb : ∀ s ∈ Set.Ioo 0 t,
      |action μ K (f s) (t-s) x| + |action μ K (g s) (t-s) x| ≤
        s^n * action μ K (v s) (t-s) x + b) :
    |z| ≤ t^(n+1) * v t x + t*b := by
  by_contra! he
  let ε := (|z| - (t^(n+1) * v t x + t*b))/3
  have hp : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  obtain ⟨u,r,A,hu,ha,hi,hr⟩ := h ε hp
  have hh := hu.power ha j d k ht ht' n hv (x := x) (b := b + ε) (by
    intro s hs
    have hc := (k.solves _ (hu.force hs.1)).dist (k.solves _ (hf s hs))
      (fun y => by simpa [action,Real.dist_eq] using hr s hs y)
      (sub_nonneg.mpr hs.2.le) x
    rw [Real.dist_eq] at hc
    linarith [hb s hs,abs_sub_abs_le_abs_sub (action μ K (r s) (t-s) x)
      (action μ K (f s) (t-s) x)])
  have he' : |z| ≤ |u t x - A t x| + ε := by
    rw [abs_sub_comm] at hi
    linarith [abs_sub_abs_le_abs_sub z (u t x - A t x)]
  have hne := mul_le_of_le_one_left hp.le ht'
  have hx : |z| - (t^(n+1) * v t x + t*b) = 3*ε := by unfold ε;ring
  linarith

lemma action_abs_plus {n : ℕ} (k : HeatKernel E μ K) (hf : Continuous (f s)) (hg : Continuous (g s))
    (h : ∀ y, |f s y| + |g s y| ≤ s^n * v s y + b) (hv : Continuous (v s))
    (ht : s ≤ t) (x : X) :
    |action μ K (f s) (t-s) x| + |action μ K (g s) (t-s) x| ≤
        s^n * action μ K (v s) (t-s) x + b := by
  have hl := sub_nonneg.mpr ht
  have hw := action_mono k (a := fun y => |f s y| + |g s y|)
    (d := fun y => s^n * v s y + b) (hf.abs.add hg.abs)
    ((continuous_const.mul hv).add continuous_const) h hl x
  rw [action_plus k hf.abs hg.abs hl,action_plus k (a := fun y => s^n * v s y)
    (d := fun _ => b) (continuous_const.mul hv) continuous_const hl,
    action_smul k hv _ hl,action_const k _ hl] at hw
  exact (add_le_add (action_abs k hf hl x) (action_abs k hg hl x)).trans hw
end
end PolarHeat.Riemann
