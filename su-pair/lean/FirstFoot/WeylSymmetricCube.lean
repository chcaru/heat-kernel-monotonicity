/-
Sum the pushforwards of the parameter cube under all permutations
of the traceless turns. This avoids a change-of-basis argument for
Haar measure. No division by the Weyl denominator enters.
-/
import FirstFoot.WeylBox

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def frame (b : Fin n) (p : Equiv.Perm (Fin n)) (x : Vec n) : Vec n :=
  chart b x ∘ p.symm

theorem frame_sum (b : Fin n) (p : Equiv.Perm (Fin n)) (x : Vec n) :
    ∑ i, frame b p x i = 0 :=
  (Equiv.sum_comp p.symm (chart b x)).trans (chart_sum b x)

theorem frame_cont (b : Fin n) (p : Equiv.Perm (Fin n)) : Continuous (frame b p) := by
  apply continuous_pi
  intro i
  simp only [frame,Function.comp_apply,chart]
  split <;> fun_prop

def region (b : Fin n) : Set (Vec n) :=
  ⋃ p : Equiv.Perm (Fin n), frame b p '' box n

theorem region_compact (b : Fin n) : IsCompact (region b) :=
  isCompact_iUnion fun p => isCompact_Icc.image (frame_cont b p)

theorem region_sum {b : Fin n} (hu : u ∈ region b) : ∑ i, u i = 0 := by
  obtain ⟨p,x,_,rfl⟩ := Set.mem_iUnion.mp hu
  exact frame_sum _ _ _

theorem chart_mem {b : Fin n} (hu : u ∈ box n) : chart b u ∈ region b :=
  Set.mem_iUnion.mpr ⟨1,u,hu,rfl⟩

def symCube (b : Fin n) := ∑ p : Equiv.Perm (Fin n), (cube n).map (frame b p)

instance (b : Fin n) : IsFiniteMeasure (symCube b) := by
  unfold symCube
  infer_instance

variable {E : Type} [NormedAddCommGroup E]

theorem frame_int (b : Fin n) (p : Equiv.Perm (Fin n))
    {f : Vec n → E} (hc : Continuous f) :
    Integrable f ((cube n).map (frame b p)) :=
  (integrable_map_measure hc.aestronglyMeasurable (frame_cont b p).aemeasurable).mpr
    (cube_int (hc.comp (frame_cont b p)))

theorem sym_int (b : Fin n) {f : Vec n → E} (hc : Continuous f) :
    Integrable f (symCube b) :=
  integrable_finsetSum_measure.mpr (fun p _ => frame_int b p hc)

theorem sym_integral [NormedSpace ℝ E] (b : Fin n) {f : Vec n → E} (hc : Continuous f) :
    (∫ x, f x ∂symCube b) = ∑ p, ∫ x, f (frame b p x) ∂cube n := by
  rw [symCube,integral_finsetSum_measure (fun p _ => frame_int b p hc)]
  exact sum_congr rfl fun p _ => integral_map (frame_cont b p).aemeasurable hc.aestronglyMeasurable

theorem sym_mono (b : Fin n) {f g : Vec n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ region b, f x ≤ g x) :
    (∫ x, f x ∂symCube b) ≤ ∫ x, g x ∂symCube b := by
  rw [sym_integral b hf,sym_integral b hg]
  refine sum_le_sum fun p _ => integral_mono_ae (cube_int (hf.comp (frame_cont b p)))
    (cube_int (hg.comp (frame_cont b p))) ?_
  filter_upwards [cube_ae n] with x hx
  exact he _ (Set.mem_iUnion.mpr ⟨p,x,hx,rfl⟩)

theorem sym_pos (b : Fin n) {f : Vec n → ℝ} (hc : Continuous f)
    (hf : ∀ x, 0 ≤ f x) (hu : u ∈ region b) (hp : 0 < f u) :
    0 < ∫ x, f x ∂symCube b := by
  rw [sym_integral b hc]
  obtain ⟨p,x,hx,rfl⟩ := Set.mem_iUnion.mp hu
  exact sum_pos' (fun i _ => integral_nonneg fun _ => hf _) ⟨p,mem_univ _,
    cube_pos (hc.comp (frame_cont b p)) (fun _ => hf _) hx hp⟩

end
end HeatKernel.FirstFoot.Weyl
