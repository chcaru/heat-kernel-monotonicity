/-
Read main first. MetricStatement spells out the atlas, length and
Laplace--Beltrami equation. Here every isometric interval from the
pole is tested, without assuming smoothness in the positive cases.

The last group of statements applies to positive mixtures. A value
at the singular point is immaterial in those statements. Convergence
is absolute and the subtraction ρ can be any function of time.
-/
import SmallRanks

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open HeatKernel.FirstFoot.MatrixHeat HeatKernel.FirstFoot.MetricHeat
open HeatKernel.FirstFoot.SmallRanks HeatKernel.FirstFoot.Weyl
open HeatKernel.FirstFoot.CommonRay HeatKernel.FirstFoot.Wronskians
open MeasureTheory Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace DegreeStatement
noncomputable section

variable {n d : ℕ} {B : Fin d → Mat n} {t R β : ℝ} {ν : Measure ℝ} {ρ : ℝ → ℝ}

theorem main (hn : 2 ≤ n) (ht : 0 < t) :
    ∃ (B : Fin (n^2-1) → Mat n) (h : Axes B),
      let hp : 0 < n := by omega
      (∀ a, Kernel hp h a (fun s => heat s a) ∧
        ∀ K, Kernel hp h a K → ∀ s, 0 < s → K s = heat s a) ∧
      (∀ a, (Decreasing h a (heat t a) ↔ n ≤ 3) ∧
        (StrictlyDecreasing h a (heat t a) ↔ n ≤ 3)) ∧
      (4 ≤ n → Rising h (heat t)) :=
  SmallRanks.main hn ht

theorem at_time (hn : 2 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n) :
    (Decreasing h a (heat t a) ↔ n ≤ 3) ∧
    (StrictlyDecreasing h a (heat t a) ↔ n ≤ 3) :=
  SmallRanks.degree hn ht h a

theorem any_solution (hn : 2 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n)
    {K : ℝ → SU n → ℝ} (hk : Kernel (by omega : 0 < n) h a K) :
    (Decreasing h a (K t) ↔ n ≤ 3) ∧
    (StrictlyDecreasing h a (K t) ↔ n ≤ 3) :=
  any_kernel hn ht h a hk

theorem times (hn : 2 ≤ n) (h : Axes B) (a : SU n) :
    ((∃ t, 0 < t ∧ Decreasing h a (heat t a)) ↔ n ≤ 3) ∧
    ((∀ t, 0 < t → StrictlyDecreasing h a (heat t a)) ↔ n ≤ 3) := by
  refine ⟨⟨?_,fun hs => ⟨1,one_pos,((at_time hn one_pos h a).1.mpr hs)⟩⟩,
    ⟨fun hf => (at_time hn one_pos h a).2.mp (hf 1 one_pos),
      fun hs _ ht => (at_time hn ht h a).2.mpr hs⟩⟩
  rintro ⟨t,ht,hk⟩
  exact (at_time hn ht h a).1.mp hk

theorem all_segments (hn : 2 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n) :
    letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
    (∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a →
      Isometry (fun r : Set.Icc (0:ℝ) R => γ r.val) →
      AntitoneOn (fun s => heat t a (γ s)) (Set.Icc 0 R)) ↔ n ≤ 3 := by
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  constructor
  · exact fun hf => (at_time hn ht h a).1.mp (fun _ hR _ h0 hg => hf _ hR _ h0 hg.2)
  exact fun hs _ hR _ h0 hg => (SmallRanks.strict hn hs ht h a hR h0 hg).antitoneOn

theorem strict (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) (h : Axes B) (a : SU n) :
    letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
    ∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a →
      Isometry (fun r : Set.Icc (0:ℝ) R => γ r.val) →
      StrictAntiOn (fun s => heat t a (γ s)) (Set.Icc 0 R) :=
  fun _ hR _ h0 hg => SmallRanks.strict hn hs ht h a hR h0 hg

theorem midpoint (hn : 0 < n) (h : Axes B) (a b z w : SU n)
    (hd : h.space.dist a b < π)
    (hz : h.space.dist a z = h.space.dist a b / 2)
    (hz' : h.space.dist z b = h.space.dist a b / 2)
    (hw : h.space.dist a w = h.space.dist a b / 2)
    (hw' : h.space.dist w b = h.space.dist a b / 2) :
    z = w ∧ a⁻¹*b = a⁻¹*z * (a⁻¹*z) := by
  have m : Halfway h a b z := ⟨hd,hz,hz'⟩
  exact ⟨m.unique hn ⟨hd,hw,hw'⟩,m.reflect hn⟩

theorem shape (hn : 0 < n) (h : Axes B) {γ : ℝ → SU n}
    (hR : 0 < R) (hg : UnitInterval h R γ) :
    ∃ U : unitary (Mat n), ∃ v : Fin n → ℝ, ∑ i, v i = 0 ∧
      (∃ c : ℝ, ∀ i, c-1/2 ≤ v i ∧ v i ≤ c+1/2) ∧
      cost (generator v) = R^2 ∧ point v ≠ 1 ∧
      ∀ r ∈ Set.Icc 0 R, star (U:Mat n) * ((γ 0)⁻¹ * γ r).val * (U:Mat n) =
        point ((r/R) • v) := by
  obtain ⟨f,hf,he⟩ := hg.restrict hR
  obtain ⟨U,v,hz,hw,hc,hp,ha⟩ := hf.shape hn hR
  refine ⟨U,v,hz,hw,hc,hp,fun r hr => ?_⟩
  simpa only [portion,view_explicit,he _ hr,he 0 ⟨le_rfl,hR.le⟩] using ha r hr

theorem maximum (hn : 0 < n) (ht : 0 < t) {x : SU n} (hx : x ≠ 1) :
    density t x < density t (1:SU n) :=
  peak_strict hn ht hx

theorem diagonal (hn : 2 ≤ n) (hs : n ≤ 3) (ht : 0 < t) {v : Fin n → ℝ}
    (hz : ∑ i, v i = 0) (hw : Width v) (hp : point v ≠ 1) :
    StrictAntiOn (fun s => density t (diagonalRay v hz s)) (Set.Icc (0:ℝ) 1) :=
  ray_strict hn hs ht hz hw hp

theorem convergence (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    (∀ U ∈ 𝓝 (1:SU n), ∃ x ∈ U, x ≠ 1 ∧ Integrable (fun t => density t x - ρ t) ν) ↔
    (∀ b : ℝ, 0 < b → Integrable (fun t => if 1 ≤ t then
      exp (-t*(((n:ℝ)^2-1)/n)) else exp (-b/t)) ν) ∧
    Integrable (fun t => (if 1 ≤ t then 1 else 0) - ρ t) ν :=
  (local_criterion (ρ := ρ) hn hne hp).1.trans
    ⟨fun h => ⟨h.1.moment,h.2⟩,fun h => ⟨⟨hne,hp,h.1⟩,h.2⟩⟩

theorem global_test (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    (∀ x : SU n, x ≠ 1 → Integrable (fun t => density t x - ρ t) ν) ↔
    (∀ U ∈ 𝓝 (1:SU n), ∃ x ∈ U, x ≠ 1 ∧ Integrable (fun t => density t x - ρ t) ν) :=
  (local_criterion hn hne hp).2

theorem maximal (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    (∀ x : SU n, x ≠ 1 → Integrable (fun t => density t x - if 1 ≤ t then 1 else 0) ν) ↔
    (∀ b : ℝ, 0 < b → Integrable (fun t => if 1 ≤ t then
      exp (-t*(((n:ℝ)^2-1)/n)) else exp (-b/t)) ν) :=
  (absolute_criterion hn hne hp).trans ⟨fun h => h.moment,fun hi => ⟨hne,hp,hi⟩⟩

theorem mixtures (hn : 2 ≤ n) (h : Axes B) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : ∀ U ∈ 𝓝 (1:SU n), ∃ x ∈ U, x ≠ 1 ∧ Integrable (fun t => density t x - ρ t) ν) :
    (∀ x : SU n, x ≠ 1 → Integrable (fun t => density t x - ρ t) ν) ∧
    (∀ a, (OrderedOff h a (fun x => ∫ t, density t x - ρ t ∂ν) ↔ n ≤ 3) ∧
      (StrictOff h a (fun x => ∫ t, density t x - ρ t ∂ν) ↔ n ≤ 3)) ∧
    (4 ≤ n → Increases h (fun x => ∫ t, density t x - ρ t ∂ν)) :=
  classify_local hn h hne hp hi

theorem finite (hn : 2 ≤ n) (h : Axes B) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) : Classification h (fun x => ∫ t, density t x ∂ν) :=
  classify_finite hn h hne hp

theorem fractional (hn : 2 ≤ n) (h : Axes B) (hb : 0 < β) :
    Classification h (fun x =>
      (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * (density t x - 1)) / Gamma β) :=
  classify_power hn h hb

theorem green (hn : 2 ≤ n) (h : Axes B) :
    Classification h (fun x => ∫ t in Set.Ioi (0:ℝ), density t x - 1) := by
  simpa only [sub_self,rpow_zero,one_mul,Gamma_one,div_one] using fractional hn h zero_lt_one

#print axioms main
#print axioms at_time
#print axioms any_solution
#print axioms times
#print axioms all_segments
#print axioms strict
#print axioms midpoint
#print axioms shape
#print axioms maximum
#print axioms diagonal
#print axioms convergence
#print axioms global_test
#print axioms maximal
#print axioms mixtures
#print axioms finite
#print axioms fractional
#print axioms green

end
end DegreeStatement
