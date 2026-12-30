/-
The infinitesimal generators of any compact point stabilizer subgroup contain the tangents of local arcs.
-/
import PolarHeat.CompactIsotropy
import PolarHeat.InfinitesimalIsometry

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set
namespace Isotropy
variable (G : M.Isotropy)

lemma power (hu : U ∈ G.carrier) (n : ℕ) : U^n ∈ G.carrier := by
  induction n with
  | zero => simpa only [pow_zero] using G.one
  | succ n ih => rw [pow_succ]; exact G.mul ih hu

theorem generates {c : ℝ → H →L[ℝ] H} (hc : c 0 = 1)
    (hd : HasDerivAt c A 0) (hg : ∀ᶠ t in 𝓝 0, c t ∈ G.carrier) (t : ℝ) :
    flow A t ∈ G.carrier := by
  have hf : HasDerivAt (fun s : ℝ => c (t*s)) (t • A) 0 := by
    have hy := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul t) (mul_zero t).symm
    simpa [Function.comp_def] using hy
  have ht : Tendsto (fun n : ℕ => t * (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t)).mul
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  exact G.compact.isClosed.mem_of_tendsto (euler (by simpa using hc) hf)
    ((ht.eventually hg).mono (fun n hn => G.power hn n))

def generators : Submodule ℝ (H →L[ℝ] H) where
  carrier := {A | ∀ t, flow A t ∈ G.carrier}
  add_mem' := by
    intro A B ha hb
    have hd : HasDerivAt (flow A * flow B) (A+B) 0 := by
      simpa using (init A).mul (init B)
    exact G.generates (by simp) hd (Eventually.of_forall fun t => G.mul (ha t) (hb t))
  zero_mem' := by
    intro t
    simpa [flow] using G.one
  smul_mem' := by
    intro s A ha t
    rw [scale]
    exact ha _

theorem kills (ha : A ∈ G.generators) : A M.o = 0 := by
  have hd : HasDerivAt (fun t => flow A t M.o) (A M.o) 0 := by
    simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) M.o)
  exact hd.unique ((hasDerivAt_const (0:ℝ) M.o).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (G.subset (ha t)).2))
end Isotropy
end SymmetricPair
end
end PolarHeat
