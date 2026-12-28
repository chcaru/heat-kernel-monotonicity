/-
Reproduction for solutions with arbitrary poles. Weak convergence for
fixed tests is enough, by the uniform boundedness argument in MovingTest.
-/
import ClassicalGroups.Kernel

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open MeasureTheory

variable {T : Anti E} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E}

namespace Kernel

variable {h : Axes T X} {P Q : group T} {K H : ℝ → group T → ℝ} {t s : ℝ}

theorem uniform (hh : Kernel h Q H) (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g, ‖H (t-s) g - H t g‖ ≤ ε := by
  let A := fun p : ℝ × ↥(group T) => (t-p.1,p.2)
  have ha : Continuous A := (continuous_const.sub continuous_fst).prodMk continuous_snd
  let V := fun p : ℝ × ↥(group T) => ‖H (t-p.1) p.2 - H t p.2‖ ≤ ε
  have hp : ∀ᶠ p in (𝓝 (0:ℝ)) ×ˢ 𝓝ˢ (Set.univ : Set (↥(group T))), V p := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall ?_
    intro g _
    rw [← nhds_prod_eq]
    have hc := (hh.joint (t-0) (by simpa using ht) g).comp (x := ((0:ℝ),g)) ha.continuousAt
    have hd := (hc.sub (((hh.regular t ht).cont.comp continuous_snd).continuousAt)).norm
    refine hd.eventually (ge_mem_nhds ?_)
    simpa [Function.comp_def,A] using he
  exact (hp.curry.filter_mono nhdsWithin_le_nhds).mono
    fun _ hs g => hs.self_of_nhdsSet g (Set.mem_univ g)

theorem reproduce (hk : Kernel h P K) (hh : Kernel h Q H) (ht : 0 < t)
    (hs : s ∈ Set.Ioo 0 t) : pairing K H t s = H t P := by
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioo (0:ℝ) t := Ioo_mem_nhdsGT ht
  obtain ⟨u,hu,hp⟩ := exists_seq_forall_of_frequently he.frequently
  have hl : Tendsto (fun j => pairing K H t (u j)) atTop (𝓝 (H t P)) :=
    varying P (w := fun j => K (u j)) (f := fun j => H (t-u j))
      (fun j => (hk.regular _ (hp j).1).cont)
      (fun j => (hh.regular _ (sub_pos.mpr (hp j).2)).cont) (hh.regular t ht).cont
      (fun p hc => (hk.source p hc).comp hu)
      (fun _ hε => hu.eventually (hh.uniform ht hε))
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl
    (Eventually.of_forall fun j => pair_const hk hh hs (hp j))

theorem reciprocal (hk : Kernel h P K) (hh : Kernel h Q H) (ht : 0 < t) :
    K t Q = H t P := by
  have h' : t/2 ∈ Set.Ioo (0:ℝ) t := ⟨half_pos ht,half_lt_self ht⟩
  rw [← reproduce hk hh ht h',← reproduce hh hk ht h']
  simp [pairing,sub_half,mul_comm]
end Kernel

end Polar
end
end HeatKernel.ClassicalGroups
