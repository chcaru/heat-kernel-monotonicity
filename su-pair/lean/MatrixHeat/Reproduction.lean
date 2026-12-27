/-
The initial data at the identity determine the constant pairing.
Translate the second solution to obtain the reproducing identity.
-/
import MatrixHeat.Fundamental
import MatrixHeat.Varying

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

theorem Fundamental.dual_limit (hk : Fundamental hn h K) (hh : Equation h H) (ht : 0 < t) :
    Tendsto (dual hn K H t) (𝓝[>] 0) (𝓝 (H t 1)) := by
  letI := su_compact hn
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioo (0:ℝ) t := Ioo_mem_nhdsGT ht
  obtain ⟨s,hs,hp⟩ := exists_seq_forall_of_frequently he.frequently
  have hl : Tendsto (fun j => dual hn K H t (s j)) atTop (𝓝 (H t 1)) :=
    varying hn (w := fun j => K (s j)) (f := fun j => H (t-s j))
      (fun j => (hk.regular _ (hp j).1).cont)
      (fun j => (hh.regular _ (sub_pos.mpr (hp j).2)).cont) (hh.regular t ht).cont
      (fun p hc => (hk.source p hc).comp hs)
      (fun _ hε => hs.eventually (hh.uniform hn ht hε))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with r hr
  exact tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds
    (Eventually.of_forall fun j => dual_eq hn hk.toEquation hh (hp j) hr)

theorem Fundamental.reproduce (hk : Fundamental hn h K) (hh : Equation h H)
    (hs : 0 < s) (ht : 0 < t) (g : SU n) :
    (∫ x, K s x * H t (g*x) ∂haar hn) = H (s+t) g := by
  have hh' := hh.translate g
  have hl := hk.dual_limit hh' (add_pos hs ht)
  have hi : s ∈ Set.Ioo 0 (s+t) := ⟨hs,lt_add_of_pos_right _ ht⟩
  have he : dual hn K (translate g H) (s+t) s = translate g H (s+t) 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
    filter_upwards [Ioo_mem_nhdsGT (add_pos hs ht)] with r hr
    exact dual_eq hn hk.toEquation hh' hi hr
  simpa only [dual,translate,add_sub_cancel_left,mul_one] using he

end
end HeatKernel.FirstFoot.MatrixHeat
