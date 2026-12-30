/-
Comparison of the error against a time power times a positive local trial kernel.
-/
import PolarHeat.TrialBarrier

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

lemma action_plus (k : HeatKernel E μ K) {a d : X → ℝ} (ha : Continuous a) (hd : Continuous d)
    (ht : 0 ≤ t) (x : X) :
    action μ K (fun y => a y + d y) t x = action μ K a t x + action μ K d t x := by
  have hh := action_sub k (a := fun y => a y + d y) (ha.add hd) hd ht x
  have he : (fun y => a y + d y) - d = a := funext fun y => add_sub_cancel_right _ _
  rw [he] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm

lemma action_abs (k : HeatKernel E μ K) {a : X → ℝ} (ha : Continuous a)
    (ht : 0 ≤ t) (x : X) :
    |action μ K a t x| ≤ action μ K (fun y => |a y|) t x := by
  have h := action_mono k (a := fun y => (-1) * a y) (continuous_const.mul ha) ha.abs
    (fun y => by simpa using neg_le_abs (a y)) ht x
  rw [action_smul k ha (-1) ht,neg_one_mul] at h
  exact abs_le.mpr ⟨neg_le.mp h,action_mono k ha ha.abs (fun y => le_abs_self _) ht x⟩

lemma action_const (k : HeatKernel E μ K) (c : ℝ) (ht : 0 ≤ t) (x : X) :
    action μ K (fun _ => c) t x = c :=
  congrFun ((k.solves _ continuous_const).unique (constant c) (by simp [action]) ht) x

/-- The barrier is a time power times another trial kernel. The residual
inequality can allow a nonlocal error, for example on the cutoff annulus. -/
theorem Trial.power (h : Trial E u f) (a : Initial μ K u A)
    (j : Trial E v g) (d : Initial μ K v B) (k : HeatKernel E μ K)
    (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ)
    (hv : ∀ s ∈ Set.Ioo 0 t, ∀ y, 0 ≤ v s y)
    (hb : ∀ s ∈ Set.Ioo 0 t,
      |action μ K (f s) (t-s) x| + |action μ K (g s) (t-s) x| ≤
        s^n * action μ K (v s) (t-s) x + b) :
    |u t x - A t x| ≤ t^(n+1) * v t x + t*b := by
  have hc (r : ℝ) (_ : 0 < r) :
      HasDerivAt (fun s => s^(n+1)) (((n:ℝ)+1)*r^n) r := by
    simpa using hasDerivAt_pow (n+1) r
  have hd := j.multiply hc (by fun_prop)
  have ha := d.multiply j k (c := fun s => s^(n+1)) (b := 0) (by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).pow (n+1))
  have he := h.sandwich a hd ha k ht (x := x) (b := b) (by
    intro s hs
    have hl := sub_nonneg.mpr hs.2.le
    have hp := (j.time hs.1)
    have hr := (j.force hs.1)
    rw [action_plus k (a := fun y => s^(n+1)*g s y) (d := fun y => ((n:ℝ)+1)*s^n*v s y)
      (continuous_const.mul hr) (continuous_const.mul hp) hl,action_smul k hr _ hl,action_smul k hp _ hl]
    have hu : 0 ≤ action μ K (v s) (t-s) x := by
      rw [← action_const k 0 hl x]
      exact action_mono k continuous_const hp (hv s hs) hl x
    have hfold : -|action μ K (g s) (t-s) x| ≤ s^(n+1) * action μ K (g s) (t-s) x := by
      apply neg_le.mp
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_of_nonneg (pow_nonneg hs.1.le _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1.le (hs.2.le.trans ht'))
    linarith [hb s hs,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (pow_nonneg hs.1.le n)) hu])
  simpa using he
end
end PolarHeat.Riemann
