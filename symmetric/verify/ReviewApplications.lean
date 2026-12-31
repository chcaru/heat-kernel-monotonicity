/-
Two applications of the public statements in paper 03.

The first compares all poles at the same time and then uses an infinite
set of times, allowing the choice of pole to vary with the time.
The second starts with a lattice and works on the metric quotient itself.
Both construct the kernel relative to ordinary Riemannian volume.
-/
import ClassificationStatement

open Bundle Manifold MeasureTheory Filter
open PolarHeat PolarHeat.Riemann PolarHeat.Riemann.TensorIsometry
open PolarHeat.Riemann.ProductMetric PolarHeat.Riemann.Levi
open scoped Manifold ContDiff Topology RealInnerProductSpace unitInterval

namespace Paper03Use

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

set_option maxHeartbeats 900000 in
/-- At any time, a single pole suffices to test all poles. Thus even with
a time-dependent choice of pole the classification is the same. -/
theorem ordinary (r : ∀ x : X, ∃ f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X X ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,E) y,
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y v,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,E) x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f x v = -v) :
    letI := intrinsic E X
    letI := borel X
    ∃ (C : Connection E X) (μ : Measure X) (K : ℝ → X → X → ℝ),
      IsLevi C ∧ Volume.Raw E μ ∧ (∀ t : ℝ, 0 < t → ∀ p q, 0 < K t p q) ∧
      (∀ p, PointHeat C μ p (fun t => K t p)) ∧
      (let S := {t : ℝ | 0 < t ∧ ∃ p : X, ∀ g : ℝ → X, g 0 = p → Affine.Minimizing E g →
        AntitoneOn (K t p ∘ g) I}
       (∀ p, S = {t | Affine.Good E p (fun u => K u p) t}) ∧
       (S.Infinite ↔ RootList E X) ∧
       (S.Infinite → ∀ t > (0:ℝ), ∀ g : ℝ → X, Affine.Minimizing E g → g 1 ≠ g 0 →
         ∀ a ∈ I, ∀ b ∈ I, a < b → K t (g 0) (g b) < K t (g 0) (g a)) ∧
       (¬RootList E X → S.Finite ∧ (CoverCriterion.CompactIrreducible E X →
         ∀ p : X, ∃ g : ℝ → X, g 0 = p ∧ Affine.Minimizing E g ∧ g 1 ≠ p ∧
           ∀ᶠ t in atTop, 0 < deriv (K t p ∘ g) 1))) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨⟨⟨C,hC⟩,μ,K,vol,pos,sol,unique⟩,_,_,_,ord⟩ :=
    ClassificationStatement.from_volume (V:=E) (Y:=X) r
  refine ⟨C,μ,K,hC,vol,pos,sol C hC,?_⟩
  have s := TensorIsometry.symmetric (E:=E) (X:=X) r
  letI := s.distance
  obtain ⟨⟨ν,H,hH⟩,_⟩ := s.kernel
  -- Compare both kernels using uniqueness and the common volume factor.
  have eq (p : X) (t : ℝ) : Affine.Good E p (fun u => K u p) t ↔ Riemann.Good H t := by
    have e := (unique C μ p _ hC vol
      (vol.ordinary hH.volume hC (hC.point_heat.mpr (hH.delta.2 p)))).2
    have hk : Affine.Good E p (fun u => K u p) t ↔
        Affine.Good E p (fun u x => (μ.real Set.univ)⁻¹ * H u p x) t := by
      by_cases h : 0 < t
      · simp only [Affine.Good,← e t h]
      · simp [Affine.Good,h]
    rw [hk, Affine.scale_good (inv_pos.mpr vol.mass),Affine.good s,s.from_pole hH p]
    rfl
  let S := {t : ℝ | 0 < t ∧ ∃ p : X, ∀ g : ℝ → X, g 0 = p → Affine.Minimizing E g →
    AntitoneOn (K t p ∘ g) I}
  have all (p : X) : S = {t | Affine.Good E p (fun u => K u p) t} := by
    ext t
    change t ∈ S ↔ Affine.Good E p (fun u => K u p) t
    constructor
    · rintro ⟨ht,q,h⟩
      exact (eq p t).mpr ((eq q t).mp ⟨ht,h⟩)
    · exact fun h => ⟨h.1,p,h.2⟩
  have cls (p : X) := (ord C μ p _ hC vol (sol C hC p)).1
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have fin (hn : ¬RootList E X) : S.Finite := by
    rw [all p]
    exact (cls p).2 hn
  have iff' : S.Infinite ↔ RootList E X := by
    refine ⟨fun hi => by_contra fun hn => hi (fin hn),fun h => ?_⟩
    obtain ⟨t,ht,hg⟩ := ((cls p).1.out 2 3).mp h
    rw [all p]
    exact (Set.infinite_range_of_injective ht).mono (Set.range_subset_iff.mpr hg)
  refine ⟨all,iff',?_,fun hn => ⟨fin hn,?_⟩⟩
  · intro hi t ht g hg ne a ha b hb hab
    have dec := ((cls (g 0)).1.out 2 1).mp (iff'.mp hi)
    exact dec t ht g rfl hg ne ha hb hab
  · intro irr q
    obtain ⟨g,e,h,n,T,_,late⟩ := (ord C μ q _ hC vol (sol C hC q)).2.2.1 irr hn
    refine ⟨g,e,h,n,?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    obtain ⟨d,hd,hder⟩ := (late t ht).self_of_nhds
    rw [hder.deriv]
    exact hd

#print axioms ordinary

open FlatBlocks

set_option maxHeartbeats 1200000 in
/-- Transfer the classification in `from_lattice` to ordinary Riemannian
volume on the original metric quotient. -/
theorem quotient (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    letI := borel (Flat L)
    ∃ (_ : ChartedSpace E (Flat L)) (_ : IsManifold 𝓘(ℝ,E) ∞ (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x))
      (C : Connection E (Flat L)) (μ : Measure (Flat L)) (K : ℝ → Flat L → Flat L → ℝ),
      (∀ x y : Flat L, edist x y = riemannianEDist 𝓘(ℝ,E) x y) ∧
      IsLevi C ∧ Volume.Raw E μ ∧ (∀ t : ℝ, 0 < t → ∀ p q, 0 < K t p q) ∧
      (∀ p, PointHeat C μ p (fun t => K t p)) ∧
      ∀ p : Flat L,
        (let S := {t : ℝ | 0 < t ∧ ∀ g : ℝ → Flat L, g 0 = p → Affine.Minimizing E g →
          AntitoneOn (K t p ∘ g) I}
         (S.Infinite ↔ StandardSum L) ∧
         (S.Infinite → ∀ t > (0:ℝ), ∀ g : ℝ → Flat L, g 0 = p → Affine.Minimizing E g →
           g 1 ≠ p → StrictAntiOn (K t p ∘ g) I) ∧
         (¬StandardSum L → S.Finite ∧ ∃ g : ℝ → Flat L,
           g 0 = p ∧ Affine.Minimizing E g ∧ g 1 ≠ p ∧
             ∀ᶠ t in atTop, 0 < deriv (K t p ∘ g) 1)) := by
  letI := borel (Flat L)
  obtain ⟨a,b,c,d,h,r,src⟩ := ClassificationStatement.from_lattice L
  haveI := FlatLaw.compact L
  have onto : Function.Surjective (proj L) := fun p => QuotientAddGroup.mk_surjective p
  haveI := onto.connectedSpace QuotientAddGroup.continuous_mk
  letI : BorelSpace (Flat L) := ⟨rfl⟩
  letI := h
  have s : Symmetric E (Flat L) := TensorIsometry.iff_symmetric.mp r
  obtain ⟨⟨ν,H,k⟩,_⟩ := s.kernel
  obtain ⟨μ,vol⟩ := Components.raw E (Flat L)
  have hc := exists_levi (E:=E) (X:=Flat L)
  let K := fun (t : ℝ) (x y : Flat L) => (μ.real Set.univ)⁻¹ * H t x y
  have sol (p : Flat L) : PointHeat (cov E (Flat L)) μ p (fun t => K t p) :=
    vol.ordinary k.volume hc (hc.point_heat.mpr (k.delta.2 p))
  refine ⟨a,b,c,d,_,μ,K,h.out,hc,vol,
    fun _ ht x y => mul_pos (inv_pos.mpr vol.mass) (k.positive ht x y),sol,?_⟩
  intro p
  -- Use the equivalence between the trace and chart heat equations.
  have law := hc.point_heat.mp ((vol.source k.volume hc).mp (sol p))
  obtain ⟨order,fail⟩ := (src p).2 ν _ k.volume law
  obtain ⟨cl,fin⟩ := (Affine.scale_order vol.mass).mp order
  have rise (hn : ¬StandardSum L) := (fail hn).unscaled vol.mass
  have all : {t : ℝ | 0 < t ∧ ∀ g : ℝ → Flat L, g 0 = p → Affine.Minimizing E g →
      AntitoneOn (K t p ∘ g) I}.Infinite ↔ StandardSum L := by
    refine ⟨fun hi => by_contra fun hn => hi (fin hn),fun hs => ?_⟩
    obtain ⟨t,ht,hg⟩ := (cl.out 2 3).mp hs
    exact (Set.infinite_range_of_injective ht).mono (Set.range_subset_iff.mpr hg)
  refine ⟨all,fun hi => (cl.out 2 1).mp (all.mp hi),fun hn => ⟨fin hn,?_⟩⟩
  obtain ⟨g,e,hg,ne,T,_,late⟩ := rise hn
  refine ⟨g,e,hg,ne,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨d,hd,hder⟩ := (late t ht).self_of_nhds
  rw [hder.deriv]
  exact hd

#print axioms quotient

end Paper03Use
