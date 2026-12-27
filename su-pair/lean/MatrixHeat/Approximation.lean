/-
On the diagonal torus every continuous group function admits
uniform approximation by waves. For Stone-Weierstrass use the star
algebra of functions restricting to finite waves. It contains every
matrix entry and therefore separates points of SU(n).
-/
import MatrixHeat.Symmetric
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem Waves.conjugate {P : Vec n → ℂ} (h : Waves P) : Waves (fun u => conj (P u)) := by
  induction h with
  | zero => simpa only [map_zero] using (Waves.zero (n := n))
  | mode m => simpa only [← wave_neg] using Waves.mode (-m)
  | add _ _ hg hh => simpa only [map_add] using hg.add hh
  | scale c _ hg => simpa only [map_mul] using hg.scale (conj c)

def diag (u : Vec n) (h : ∑ i, u i = 0) : SU n := ⟨point u,point_special h⟩

def algebra (n : ℕ) : StarSubalgebra ℂ C(SU n,ℂ) where
  carrier := {f | ∃ P, Waves P ∧ ∀ u h, f (diag u h) = P u}
  zero_mem' := ⟨_,.zero,fun _ _ => rfl⟩
  one_mem' := ⟨_,Waves.one,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨P,hp,he⟩ ⟨Q,hq,hf⟩
    exact ⟨_,hp.add hq,fun u h => congrArg₂ (· + ·) (he u h) (hf u h)⟩
  mul_mem' := by
    rintro f g ⟨P,hp,he⟩ ⟨Q,hq,hf⟩
    exact ⟨_,hp.mul hq,fun u h => congrArg₂ (· * ·) (he u h) (hf u h)⟩
  algebraMap_mem' := by
    intro c
    refine ⟨_,Waves.one.scale c,fun u h => ?_⟩
    exact (mul_one c).symm
  star_mem' := by
    rintro f ⟨P,hp,he⟩
    exact ⟨_,hp.conjugate,fun u h => congrArg conj (he u h)⟩

def entry (i j : Fin n) : C(SU n,ℂ) :=
  ⟨fun g => g.val i j,continuous_subtype_val.matrix_elem i j⟩

theorem entry_mem (i j : Fin n) : entry i j ∈ algebra n := by
  by_cases h : i = j
  · subst j
    refine ⟨_,.mode (Pi.single i 1),fun u hu => ?_⟩
    simp [entry,diag,point,wave_single,zeta_phase]
  refine ⟨_,.zero,fun u hu => ?_⟩
  simp [entry,diag,point,h]

theorem separates (n : ℕ) : (algebra n).SeparatesPoints := by
  intro g h hne
  have he : ∃ i j, g.val i j ≠ h.val i j := by
    by_contra! hh
    exact hne (Subtype.ext (Matrix.ext hh))
  obtain ⟨i,j,hi⟩ := he
  exact ⟨_,⟨entry i j,entry_mem i j,rfl⟩,hi⟩

theorem approximate (hn : 0 < n) {f : SU n → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, Waves P ∧ ∀ u h, ‖P u - f (diag u h)‖ < ε := by
  letI := su_compact hn
  let F : C(SU n,ℂ) := ⟨f,hf⟩
  have hm : F ∈ (algebra n).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      _ (separates n)]
    trivial
  have hs : F ∈ closure (algebra n : Set C(SU n,ℂ)) := hm
  obtain ⟨G,hG,hg⟩ := Metric.mem_closure_iff.mp hs ε hε
  obtain ⟨P,hp,he⟩ := hG
  rw [dist_comm,dist_eq_norm,ContinuousMap.norm_lt_iff _ hε] at hg
  refine ⟨P,hp,fun u h => ?_⟩
  rw [← he u h]
  exact hg (diag u h)

end
end HeatKernel.FirstFoot.MatrixHeat
