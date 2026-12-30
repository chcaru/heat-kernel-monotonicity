/-
Polynomial rank bound and exhaustion by a maximal finite stable space.
-/
import PolarHeat.IntrinsicSpectrum
import PolarHeat.BallVolume
import PolarHeat.SpectralBall

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

open Module Metric

variable {B : ℝ}

theorem rank_bound (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ W : Submodule ℝ C(X,ℝ),
      Stable E W → W ≤ cutoff E X B →
      (finrank ℝ W : ℝ) ≤ C * (B+1)^finrank ℝ E := by
  haveI := s.connected
  let x := Classical.arbitrary X
  obtain ⟨c,hc,hh⟩ := v.lower x
  let n := finrank ℝ E
  refine ⟨4*2^n/c,by positivity,fun B hB W h hw => ?_⟩
  obtain ⟨H,h₁,h₂,h₃,j,p⟩ := system_exists μ h.finite
  have hg := ball_bound s (s.law v) p h hw hB x
  have hb := hh (1/(2*(B+1))) (by positivity) (by rw [div_le_iff₀ (by positivity)];linarith)
  have hi := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans hg
  rw [← p.image,LinearMap.finrank_range_of_inj p.injective]
  rw [div_pow,one_pow,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),mul_pow] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  unfold n
  linarith

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem finite_cutoff (h : ∃ C : ℝ, ∀ W : Submodule ℝ C(X,ℝ),
    Stable E W → W ≤ cutoff E X B → (finrank ℝ W : ℝ) ≤ C) :
    Stable E (cutoff E X B) := by
  let S := {n : ℕ | ∃ W : Submodule ℝ C(X,ℝ), Stable E W ∧ W ≤ cutoff E X B ∧ finrank ℝ W = n}
  have hb : Stable E (⊥ : Submodule ℝ C(X,ℝ)) := by
    refine ⟨Submodule.fg_bot,fun f hf => ?_,fun e f hf => ?_⟩
    · rw [show f = 0 from hf]
      exact (constants E X).smooth _ (Submodule.zero_mem _)
    rw [show f = 0 from hf,map_zero]
    exact Submodule.zero_mem _
  have hn : S.Nonempty := ⟨_,_,hb,bot_le,rfl⟩
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hs : BddAbove S := by
    refine ⟨N,?_⟩
    rintro _ ⟨W,hw,he,rfl⟩
    exact Nat.cast_le (α := ℝ) |>.mp ((hC _ hw he).trans hN.le)
  obtain ⟨W,hW,hw,hr⟩ := Nat.sSup_mem hn hs
  suffices eq : cutoff E X B ≤ W by rwa [le_antisymm eq hw]
  refine iSup_le fun r => iSup_le fun h f hf => ?_
  obtain ⟨V,hV,hv⟩ := hf.1
  let U := V ⊓ space E X r
  have hu := hW.add (intersect hV r)
  have hp : W ⊔ U ≤ cutoff E X B := sup_le hw (inf_le_right.trans
    (le_iSup_of_le r (le_iSup_of_le h le_rfl)))
  have hmax : finrank ℝ (W ⊔ U : Submodule ℝ C(X,ℝ)) ≤ finrank ℝ W := by
    rw [hr]
    exact le_csSup hs ⟨_,hu,hp,rfl⟩
  haveI := (Submodule.fg_iff_finiteDimensional _).mp hu.finite
  rw [Submodule.eq_of_le_of_finrank_le le_sup_left hmax]
  exact Submodule.mem_sup_right (show f ∈ U from ⟨hv,hf⟩)

end
end PolarHeat.Riemann.Modes
