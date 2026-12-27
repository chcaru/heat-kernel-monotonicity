/-
One ray for a family of measures. In particular the rising interval
can be fixed before choosing any positive power of the inverse
Laplacian. Times are positive and the heat generator is Δ.
-/
import JointRays

open HeatKernel.FirstFoot
open HeatKernel.FirstFoot.Turns (Mat SU)
open HeatKernel.FirstFoot.Weyl (density)
open HeatKernel.FirstFoot.MatrixHeat (heat)
open HeatKernel.FirstFoot.MetricHeat HeatKernel.FirstFoot.CommonRay
open HeatKernel.FirstFoot.SmallRanks HeatKernel.FirstFoot.JointRays
open MeasureTheory Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace OrderStatement
noncomputable section

variable {n d e : ℕ} {B : Fin d → Mat n} {D : Fin e → Mat (d+2)}
variable {x y z : SU n} {β p b : ℝ} {ν : Measure ℝ}
variable {u v : ℕ → ℝ} {ι : Type} {m : ι → Measure ℝ}

theorem main (hn : 4 ≤ n) (h : Axes B) :
    Together h (fun i : Set.Ioi (0:ℝ) => potential i.val)
      (fun i => (1 / CommonRay.gap n)^i.val - (1 / (2*CommonRay.gap n))^i.val) :=
  normalized_arc hn h

theorem interval (hn : 4 ≤ n) (h : Axes B) :
    ∃ R b c : ℝ, 0 < b ∧ b < R ∧ 0 < c ∧ ∀ x : SU n,
      ∃ γ : ℝ → SU n, γ 0 = x ∧ h.Segment γ R ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ R → h.space.dist (γ r) (γ s) = s-r) ∧
        ∀ β : ℝ, 0 < β →
          let f := fun s => potential β (x⁻¹ * γ s)
          (∀ r ∈ Set.Icc b R, 0 < c * JointRays.multiplier n β ∧
            c * JointRays.multiplier n β ≤ deriv f r) ∧ StrictMonoOn f (Set.Icc b R) := by
  obtain ⟨X,hX,_,_,_,b,hb,c,hc,hh⟩ := main hn h
  refine ⟨_,b,c,hb.1,hb.2,hc,fun x => ?_⟩
  obtain ⟨h0,hg,hd,he⟩ := hh x
  exact ⟨_,h0,hg,hd,fun β hβ =>
    ⟨fun r hr => ⟨mul_pos hc (multiplier_pos (by omega) hβ),(he ⟨β,hβ⟩).1 r hr⟩,
      (he ⟨β,hβ⟩).2⟩⟩

theorem orders (hn : 4 ≤ n) (h : Axes B) (x : SU n) (E : Set ℝ) :
    (RisingOrders h x E ↔ BddBelow E) ∧ (Opposite h x E ↔ BddBelow E) :=
  order_criterion hn h x E

theorem powers (hn : 4 ≤ n) (h : Axes B) :
    ∃ b : ℝ, 0 < b ∧ Together h (fun i : Set.Ioi (0:ℝ) => potential i.val)
      (fun i => factorMass n b i.val) := all_positive hn h

theorem half_line (hn : 4 ≤ n) (h : Axes B) (α : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Together h (fun i : Set.Ici α => orderKernel i.val)
      (fun i => mass n b (powerLaw i.val)) := half_order hn h α

theorem formula (hn : 2 ≤ n) (β : ℝ) (hxy : x ≠ y) :
    IntegrableOn (fun t => t^(β-1) * (heat t x y - offset 1 t)) (Set.Ioi (0:ℝ)) ∧
    orderKernel β (x⁻¹*y) =
      ∫ t in Set.Ioi (0:ℝ), t^(β-1) * (heat t x y - offset 1 t) :=
  order_integral hn β (inv_mul_eq_one.not.mpr hxy)

theorem classify (hn : 2 ≤ n) (h : Axes B) (β : ℝ) :
    Classification h (orderKernel β) :=
  classify_mixture hn h (all_orders hn β)

theorem fraction (hn : 2 ≤ n) (hβ : 0 < β) (hxy : x ≠ y) :
    potential β (x⁻¹*y) = (Gamma β)⁻¹ * orderKernel β (x⁻¹*y) -
      (Gamma β)⁻¹ * (∫ t, 1 - offset 1 t ∂powerLaw β) :=
  potential_eq hn hβ (inv_mul_eq_one.not.mpr hxy)

theorem raw_moment (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y) (hp : 0 < p) :
    IntegrableOn (fun t => t^(-p-1)*heat t x y) (Set.Ioi (0:ℝ)) ∧
      0 < ∫ t in Set.Ioi (0:ℝ), t^(-p-1)*heat t x y :=
  ⟨raw_int hn h hxy hp,raw_pos hn h hxy hp⟩

theorem distance (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y) :
    Tendsto (fun p : ℝ => ((∫ t in Set.Ioi (0:ℝ), t^(-p-1) * heat t x y) /
      Gamma p)^(-1/p)) atTop (𝓝 ((h.space.dist x y)^2/4)) :=
  distance_limit hn h hxy

theorem negative_orders (hn : 2 ≤ n) (h : Axes B)
    (hy : 0 < h.space.dist x y) (hz : h.space.dist x y < h.space.dist x z) :
    ∀ᶠ p in atTop, orderKernel (-p) (x⁻¹*z) < orderKernel (-p) (x⁻¹*y) :=
  fixed_pair hn h hy hz

theorem balanced (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Set.Ioc (0:ℝ) c, ∀ a C : ℝ, 0 < a → 0 < C →
    ∀ (ι : Type) (m : ι → Measure ℝ), (∀ i, Admissible (d+2) (m i)) →
    (∀ i, mass (d+2) b (m i) ≤ C * late (d+2) b a (m i)) →
    Terminal d (fun i => mixture (m i)) (fun i => mass (d+2) b (m i)) := by
  obtain ⟨c,hc,hh⟩ := controlled hd
  exact ⟨c,hc,fun b hb _ _ ha hC _ _ => joint_strip hd ha hb.1 hC (hh b hb.2)⟩

theorem tilts (hd : 2 ≤ d) (hν : Admissible (d+2) ν) {ρ : ι → ℝ → ℝ}
    (hi : ∀ i, Centering (d+2) (m i) (ρ i)) (ht : ∀ i, Tilt ν (m i)) :
    ∃ b : ℝ, 0 < b ∧ Terminal d (fun i => renormalized (m i) (ρ i))
      (fun i => mass (d+2) b (m i)) := all_shifts hd hν hi ht

theorem families (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    Families d u v ↔ Tendsto (fun k => v k/u k) atTop (𝓝 0) :=
  sharp_families hd hu hv hl

theorem schedule (hd : 2 ≤ d) (α : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Works d (fun i : Set.Ici α => orderKernel i.val)
      (fun i => mass (d+2) b (powerLaw i.val)) CommonRay.spacing (fun k => CommonRay.spacing k^2) :=
  order_schedule hd α

theorem explicit (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      let u := 1 / ((k:ℝ)+1)
      let y := projection d-u
      let J := Set.Icc (1-u^2) 1
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-u^2 ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ x : SU (d+2), ∀ β : ℝ, 0 < β →
        let f := fun s => potential β (x⁻¹*(x*onAxis d y s))
        (∀ r ∈ J, c*u*JointRays.multiplier (d+2) β ≤ deriv f r) ∧ StrictMonoOn f J := by
  obtain ⟨c,hc,hh⟩ := power_schedule hd
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with k hk
  refine ⟨hk.1,hk.2.1,fun x β hβ => ?_⟩
  simpa only [inv_mul_cancel_left,CommonRay.spacing] using hk.2.2 ⟨β,hβ⟩

theorem geometry (hd : 2 ≤ d) (h : Axes D) :
    ∀ᶠ k : ℕ in atTop,
      let y := projection d - CommonRay.spacing k
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < reach d y ∧
      (∀ r, (onAxis d y r).val = Turns.point (r • Radial.lift d y)) ∧ ∀ x : SU (d+2),
      let γ := fun r => x * onAxis d y (r/reach d y)
      γ 0 = x ∧ h.Segment γ (reach d y) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ reach d y → h.space.dist (γ r) (γ s) = s-r) :=
  rational_segment hd h

#print axioms main
#print axioms interval
#print axioms orders
#print axioms powers
#print axioms half_line
#print axioms formula
#print axioms classify
#print axioms fraction
#print axioms raw_moment
#print axioms distance
#print axioms negative_orders
#print axioms balanced
#print axioms tilts
#print axioms families
#print axioms schedule
#print axioms explicit
#print axioms geometry

end
end OrderStatement
