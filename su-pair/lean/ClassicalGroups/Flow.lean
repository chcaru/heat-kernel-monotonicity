/-
Classical radial heat flow. Smoothness only in space, the divergence
form differential equation, continuity of its right-hand side and the
point source are imposed. There is no spectral or monotonicity condition.
-/
import ClassicalGroups.Green

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ} {F : ℝ → Coord r → ℝ}

structure Flow (r : ℕ) (F : ℝ → Coord r → ℝ) : Prop where
  spatial : ∀ t, 0 < t → ContDiff ℝ 2 (F t)
  symmetric : ∀ t, 0 < t → ∀ x (σ : Equiv.Perm (Fin r)), F t (x ∘ σ) = F t x
  equation : ∀ t, 0 < t → ∀ θ, HasDerivAt (fun s => G.jacobian θ * F s (coords θ))
    (lap G.jacobian (F t ∘ coords) θ) t
  joint : ∀ t, 0 < t → ∀ θ, ContinuousAt (fun p : ℝ × Coord r =>
    lap G.jacobian (F p.1 ∘ coords) p.2) (t,θ)
  source : ∀ f, Continuous f →
    Tendsto (fun t => G.weyl (fun x => F t x * f x)) (𝓝[>] 0) (𝓝 (f 1))

@[fun_prop] theorem weight_smooth : ContDiff ℝ 1 G.weight := by
  cases G <;> simp only [weight] <;> fun_prop

@[fun_prop] theorem coords_smooth : ContDiff ℝ 2 (@coords r) :=
  AnalyticOnNhd.contDiff fun x _ => coords_analytic x

@[fun_prop] theorem denom_cont : Continuous (@denom r) := delta_cont.comp coords_smooth.continuous

@[fun_prop] theorem plain_smooth : ContDiff ℝ 1 (G.plain (r := r)) := by
  unfold plain tensor
  fun_prop

@[fun_prop] theorem jacobian_smooth : ContDiff ℝ 1 (G.jacobian (r := r)) := by
  have hc : ContDiff ℝ 1 (@coords r) := AnalyticOnNhd.contDiff fun x _ => coords_analytic x
  have hd : ContDiff ℝ 1 (delta (R := ℝ) (r := r)) := by
    unfold delta
    simp only [Matrix.det_vandermonde]
    fun_prop
  exact G.plain_smooth.mul ((hd.comp hc).pow 2)

@[fun_prop] theorem factor_cont (r : ℕ) : Continuous (G.factor r) := by
  unfold factor
  fun_prop

theorem bank_joint (ht : 0 < t) (θ : Coord r) (i j : Fin r) :
    ContinuousAt (fun p : ℝ × Coord r => G.bank p.1 i (p.2 j)) (t,θ) :=
  (G.wave_joint i.rev ht (θ j)).comp (x := (t,θ)) (f := fun p : ℝ × Coord r => (p.1,p.2 j))
    (by fun_prop)

theorem next_joint (ht : 0 < t) (θ : Coord r) (i j : Fin r) :
    ContinuousAt (fun p : ℝ × Coord r => G.nextBank p.1 i (p.2 j)) (t,θ) :=
  (G.wave_joint (i.rev.val+1) ht (θ j)).comp (x := (t,θ)) (f := fun p : ℝ × Coord r => (p.1,p.2 j))
    (by fun_prop)

theorem continuousAt_finsetSum {ι X : Type*} [TopologicalSpace X] {x : X}
    {f : ι → X → ℝ} (s : Finset ι) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum (a := fun i => f i x) s h

theorem continuousAt_finsetProd {ι X : Type*} [TopologicalSpace X] {x : X}
    {f : ι → X → ℝ} (s : Finset ι) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i ∈ s, f i y) x :=
  tendsto_finsetProd (a := fun i => f i x) s h

theorem numerator_joint (ht : 0 < t) (θ : Coord r) :
    ContinuousAt (fun p : ℝ × Coord r => G.numerator p.1 p.2) (t,θ) := by
  unfold numerator
  apply ContinuousAt.mul (by fun_prop)
  simp only [block_eq,tensor,Function.comp_apply]
  exact continuousAt_finsetSum _ fun σ _ => continuousAt_const.mul
    (continuousAt_finsetProd _ fun j _ => G.bank_joint ht θ (σ j) j)

theorem velocity_joint (ht : 0 < t) (θ : Coord r) :
    ContinuousAt (fun p : ℝ × Coord r => G.velocityDet p.1 p.2) (t,θ) := by
  unfold velocityDet
  apply ContinuousAt.mul (by fun_prop)
  simp only [bumpDet,bump,Function.comp_apply]
  exact continuousAt_finsetSum _ fun σ _ => continuousAt_const.mul
    (continuousAt_finsetSum _ fun i _ =>
      (continuousAt_finsetProd _ fun j _ => G.bank_joint ht θ (σ j) j).mul
      (G.next_joint ht θ (σ i) i))

theorem angular_lap_joint (ht : 0 < t) (θ : Coord r) :
    ContinuousAt (fun p : ℝ × Coord r => lap G.jacobian (G.angular p.1) p.2) (t,θ) := by
  have hn := G.numerator_joint ht θ
  have hv := G.velocity_joint ht θ
  have hp := G.plain_smooth (r := r) |>.continuous
  apply (ContinuousAt.mul (show ContinuousAt
    (fun p : ℝ × Coord r => G.plain p.2 * denom p.2) (t,θ) by fun_prop)
    ((continuousAt_const (y := G.energy (@Fin.val r)) |>.mul hn).add hv)).congr
  filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with p hp
  exact ((G.angular_flux hp r).laplacian p.2).symm

theorem radial_flow (r : ℕ) : G.Flow r (G.radial (r := r)) where
  spatial _ ht := AnalyticOnNhd.contDiff fun x _ => G.radial_analytic ht x
  symmetric _ ht := G.radial_symmetric ht
  equation _ ht := G.angular_heat ht
  joint _ ht := G.angular_lap_joint ht
  source _ hf := G.point_source hf
end Family
end
end HeatKernel.ClassicalGroups
