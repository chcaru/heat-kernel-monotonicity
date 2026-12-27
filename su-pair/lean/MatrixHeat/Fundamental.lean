/-
A classical fundamental solution, with the initial
condition against all continuous group tests and Haar probability.
Compactness makes the return from t-s to t uniform in the group.
-/
import MatrixHeat.Dual

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K H : ℝ → SU n → ℝ} {hn : 0 < n} {s : ℝ}

structure Fundamental (hn : 0 < n) (h : Frame B) (K : ℝ → SU n → ℝ) : Prop extends Equation h K where
  source : ∀ f : SU n → ℝ, Continuous f →
    Tendsto (fun t => ∫ g, K t g * f g ∂haar hn) (𝓝[>] 0) (𝓝 (f 1))

theorem fundamental (hn : 0 < n) (h : Frame B) : Fundamental hn h density :=
  ⟨equation hn h,fun _ hf => haar_source hn hf⟩

theorem Equation.uniform (hn : 0 < n) (hh : Equation h H) (ht : 0 < t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g, ‖H (t-s) g - H t g‖ ≤ ε := by
  letI := su_compact hn
  let A := fun p : ℝ × SU n => (t-p.1,p.2)
  have ha : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
  let P := fun p : ℝ × SU n => ‖H (t-p.1) p.2 - H t p.2‖ ≤ ε
  have hp : ∀ᶠ p in (𝓝 (0:ℝ)) ×ˢ 𝓝ˢ (Set.univ : Set (SU n)), P p := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall ?_
    intro g _
    rw [← nhds_prod_eq]
    have hu : A (0,g) ∈ Set.Ioi (0:ℝ) ×ˢ Set.univ := ⟨by simpa [A] using ht,trivial⟩
    have hc := (hh.joint.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hu)).comp
      (x := ((0:ℝ),g)) ha.continuousAt
    have hd := (hc.sub (((hh.regular t ht).cont.comp continuous_snd).continuousAt)).norm
    refine hd.eventually (ge_mem_nhds ?_)
    simpa [Function.comp_def,A] using he
  exact (hp.curry.filter_mono nhdsWithin_le_nhds).mono
    fun _ hs g => hs.self_of_nhdsSet g (Set.mem_univ g)

end
end HeatKernel.FirstFoot.MatrixHeat
