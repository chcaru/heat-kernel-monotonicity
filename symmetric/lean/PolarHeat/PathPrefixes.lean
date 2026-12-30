/-
Projection of a saturated clopen set and the continuous family of prefixes of a path.
-/
import PolarHeat.HomotopyLocally

open Filter Topology Set Function
open scoped Topology unitInterval

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {Z : Type} [TopologicalSpace Z] {x y : X}

theorem constant_over {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Z → Y} (hf : IsQuotientMap f) {s : Set Z} (hs : IsClopen s)
    (h : ∀ z ∈ s, ∀ w, f w = f z → w ∈ s) (hn : s.Nonempty) : ∀ z, z ∈ s := by
  have he : f ⁻¹' (f '' s) = s := by
    refine le_antisymm ?_ (subset_preimage_image f s)
    rintro w ⟨z,hz,he⟩
    exact h z hz w he.symm
  have hh : IsClopen (f '' s) := by
    constructor
    · rw [(isQuotientMap_iff_isClosed.mp hf).2,he]
      exact hs.1
    rw [← isClosed_compl_iff,(isQuotientMap_iff_isClosed.mp hf).2,preimage_compl,he]
    exact hs.2.isClosed_compl
  intro z
  rw [← he,hh.eq_univ (hn.image f)]
  trivial

def prefixPath (p : Path x y) (t : I) : Path x (p t) where
  toFun s := p (t*s)
  continuous_toFun := p.continuous.comp (continuous_const.mul continuous_id)
  source' := by simp
  target' := by simp

theorem prefix_cont (p : Path x y) :
    Continuous (fun z : I × I => prefixPath p z.1 z.2) :=
  p.continuous.comp (continuous_fst.mul continuous_snd)

theorem prefix_zero (p : Path x y) :
    prefixPath p 0 = (Path.refl x).cast rfl p.source := by
  ext s
  change p (0*s) = x
  rw [zero_mul,p.source]

theorem prefix_one (p : Path x y) : prefixPath p 1 = p.cast rfl p.target := by
  ext s
  change p (1*s) = p s
  rw [one_mul]

end
end PolarHeat
