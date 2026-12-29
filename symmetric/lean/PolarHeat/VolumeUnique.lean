/-
The probability normalization determines a unique Riemannian volume by gluing the local chart formula.
-/
import PolarHeat.IntrinsicVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable [MeasurableSpace X] {μ ν : Measure X}

lemma ProbabilityVolume.chart_mass (h : ProbabilityVolume E μ) :
    ∃ C > (0:ℝ), ∀ x : X, ∀ U : Set X, IsOpen U → U ⊆ (chartAt E x).source →
      μ.real U = C * (letI : MeasurableSpace E := borel E
                      letI : BorelSpace E := ⟨rfl⟩
                      (∫⁻ z in chartAt E x '' U, ENNReal.ofReal (density E x z)
                        ∂(Measure.addHaar : Measure E)).toReal) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨C,hC,hh⟩ := h.2
  refine ⟨C,hC,?_⟩
  intro x U hu hU
  let e := chartAt E x
  have he : e.symm '' (e '' U) = U := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [e.left_inv (hU hy)]
    exact fun hz => ⟨_,⟨z,hz,rfl⟩,e.left_inv (hU hz)⟩
  have hv := hh x (e '' U) (e.isOpen_image_of_subset_source hu hU)
    ((Set.image_mono hU).trans_eq e.image_source_eq_target)
  rw [he] at hv
  rw [measureReal_def,hv]
  simp only [ENNReal.ofReal_mul hC.le,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le]
  rfl


theorem ProbabilityVolume.unique [BorelSpace X] [CompactSpace X]
    (h : ProbabilityVolume E μ) (k : ProbabilityVolume E ν) : μ = ν := by
  classical
  haveI := h.1
  haveI := k.1
  obtain ⟨C,hC,hμ⟩ := h.chart_mass
  obtain ⟨D,_,hν⟩ := k.chart_mass
  let S (x : X) := (chartAt E x).source
  have ho (x) : IsOpen (S x) := (chartAt E x).open_source
  have loc (x : X) (U : Set X) (hu : IsOpen U) (hs : U ⊆ S x) :
      D*μ.real U = C*ν.real U := by
    rw [hμ x U hu hs,hν x U hu hs]
    ring
  have aux (U : Set X) (hu : IsOpen U) (s : Finset X) :
      D*μ.real (U ∩ ⋃ x ∈ s, S x) = C*ν.real (U ∩ ⋃ x ∈ s, S x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s _ ih =>
      rw [Finset.set_biUnion_insert,Set.inter_union_distrib_left]
      have hi : IsOpen (U ∩ ⋃ y ∈ s, S y) :=
        hu.inter (isOpen_iUnion fun y => isOpen_iUnion fun _ => ho y)
      have h1 := loc x _ (hu.inter (ho x)) Set.inter_subset_right
      have h2 := loc x _ ((hu.inter (ho x)).inter hi)
        (Set.inter_subset_left.trans Set.inter_subset_right)
      linear_combination h1 + ih - h2 +
        D * measureReal_union_add_inter (s := U ∩ S x) (μ := μ) hi.measurableSet -
        C * measureReal_union_add_inter (s := U ∩ S x) (μ := ν) hi.measurableSet
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover S ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_chart_source E x⟩)
  have all (U) (hu : IsOpen U) : D * μ.real U = C * ν.real U := by
    simpa only [Set.univ_subset_iff.mp hs,Set.inter_univ] using aux U hu s
  have hd : D = C := by simpa only [probReal_univ,mul_one] using all _ isOpen_univ
  subst D
  refine Measure.ext_of_generateFrom_of_iUnion {U | IsOpen U} (fun _ => Set.univ)
    BorelSpace.measurable_eq isPiSystem_isOpen (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0,Set.mem_univ x⟩) (fun _ => isOpen_univ)
    (fun _ => measure_ne_top _ _) (fun U hU => ?_)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (mul_left_cancel₀ hC.ne' (all _ hU))

end
end PolarHeat.Riemann
