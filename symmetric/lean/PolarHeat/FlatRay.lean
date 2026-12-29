/-
A fixed rising radius or the acute triangle law. Only the projected shell sums are needed.
-/
import PolarHeat.FlatBandLaw

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Module MeasureTheory

variable [FiniteDimensional ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) {L : Submodule ℤ V} {x y v : V} {t : ℝ}


def RayRise (L : Submodule ℤ V) :=
  ∃ x, InCell L x ∧ x ≠ 0 ∧ ∀ᶠ t in atTop,
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => flatKernel L t (s • x)) d 1

variable [DiscreteTopology L] [IsZLattice ℝ L]

structure Presentation (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop where
  regular : RegularKernel L G
  scale : ∀ t, 0 < t → ∃ a : ℝ, 0 < a ∧ G t = fun x => a * flatKernel L t x

theorem packet (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (τ : Type) (D : Spectrum V τ), Law L emptyRoots D ∧ Presentation L D.profile := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨d,B,rfl⟩ := basis_of_periods L
  have h := law_expansion B
  exact ⟨_,_,h,(expansion B).regular h.periodic,fun _ ht =>
    ⟨_,scale_pos B ht,as_theta B ht⟩⟩

variable {G : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
lemma Presentation.ray (p : Presentation L G) (h : NormalRise L G) : RayRise L := by
  obtain ⟨x,z,hz,hp⟩ := h
  refine ⟨_,hz.translate,?_,?_⟩
  · obtain ⟨t,ht⟩ := hp.exists
    exact fun h₀ => by rw [h₀,map_zero] at ht;exact lt_irrefl _ ht
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with t ht ht'
  obtain ⟨a,ha,he⟩ := p.scale t ht'
  refine ⟨_,div_pos ht ha,?_⟩
  have hd := ((p.regular.periodic t ht').endpoint
    ((p.regular.smooth _ ht').differentiable one_ne_zero x) hz.1).div_const a
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    by simp only [he,mul_div_cancel_left₀ _ ha.ne'])

lemma Presentation.zero (p : Presentation L G) (h : ¬ NormalRise L G)
    (hp : PointTest L x v) (s : ℝ) (hs : 0 < s) : dtheta L s x v = 0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (p.regular.normals h x)
  apply torus_zeros L x v (Set.Ioi_infinite (max a 0)) _ s hs
  intro t ht
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (show max a 0 < t from ht)
  refine ⟨h₂,?_⟩
  have he := hp _ (ha t h₁.le)
  obtain ⟨c,hc,hg⟩ := p.scale t h₂
  have ht' := (theta_deriv L (show 0 < (4*t)⁻¹ by positivity) x).const_mul c
  rw [hg,flatKernel,ht'.fderiv] at he
  exact (mul_eq_zero.mp he).resolve_left hc.ne'

theorem triangle (h : ¬RayRise L) : TriangleLaw L := by
  classical
  obtain ⟨τ,D,-,p⟩ := packet L
  intro q v w a
  have e (z) (hz : Nearest L q z) : PointTest L q z := by
    intro F hh
    have h₁ := a.contact.point a.center F hh
    have h₂ := a.contact.point hz F hh
    rw [sub_zero] at h₁
    rw [map_sub,h₁] at h₂
    linarith
  have ht : ∀ z, z ∈ ({0, v, w} : Finset V) ↔ z ∈ L ∧ ‖q - z‖ ^ 2 = ‖q‖ ^ 2 := by
    intro z
    simp only [mem_insert,mem_singleton,← a.points]
    constructor
    · intro hz
      exact ⟨hz.1, by rw [hz.eq_dist a.center,sub_zero]⟩
    rintro ⟨hz,he⟩
    rw [a.center.nearest_iff hz]
    rw [norm_sub_sq_real] at he
    linarith
  have he (z) (hz : Nearest L q z) :
      ⟪q,z⟫ + ⟪q-v,z⟫ + ⟪q-w,z⟫ = 0 := by
    have hu (s) (hs : 0 < s) : (distanceSeries L q z).value s = 0 := by
      have hh := p.zero (mt p.ray h) (e z hz) _ hs
      rw [dtheta_series L hs] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by positivity)
    have hh := (distanceSeries L q z).zero_iff.mp hu (‖q‖^2)
    rw [distanceSeries_mass L _ _ _ _ ht] at hh
    simpa [a.first.symm,a.second.symm,a.sep,inner_add_left,add_assoc] using hh
  exact a.equilateral (he _ a.left) (he _ a.right)
end
end PolarHeat.FlatLaw
