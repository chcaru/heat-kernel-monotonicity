/-
Raising the permitted polynomial degree erases lower responses.
Multiplying an exactly centered column by time preserves its response.
-/
import FootCurvature.Leading

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {c v y a b u w : ℝ} {d r k : ℕ} {P Q : ℝ → Coeff}
variable {F G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}

theorem Lead.up (hf : Lead c d F A b) : Lead c (d+1) F A 0 := by
  obtain ⟨P,hp,hf⟩ := hf
  have h := hp.scale tendsto_inv_atTop_zero
  rw [zero_mul] at h
  refine ⟨_,h,?_⟩
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with t ht he
  intro x
  rw [ht,value_scale,factor,factor,pow_succ]
  field_simp

theorem Lead.higher (hf : Lead c d F A b) (hd : d < r) : Lead c r F A 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ r from hd)
  induction k with
  | zero => exact hf.up
  | succ k ih => exact (ih (by omega)).up

theorem Lead.times (hf : Lead c d F (fun _ => 0) b) :
    Lead c (d+1) (fun t x => t * F t x) (fun _ => 0) b := by
  obtain ⟨P,hp,hf⟩ := hf
  refine ⟨_,hp,?_⟩
  filter_upwards [hf] with t ht
  intro x
  rw [ht,factor,factor,pow_succ]
  ring

theorem Lead.sum {ι : Type*} (s : Finset ι) {G : ι → ℝ → ℝ → ℝ}
    {U : ι → ℝ → ℝ} {V : ι → ℝ} (h : ∀ i, Lead c d (G i) (U i) (V i)) :
    Lead c d (fun t x => ∑ i ∈ s, G i t x) (fun t => ∑ i ∈ s, U i t) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lead.constant c d (fun _ => 0)
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

def Response (c : ℝ) (d : ℕ) (F : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∃ A : ℝ → ℝ, Tendsto A atTop (𝓝 a) ∧ Lead c d F A b

theorem Lead.response (h : Lead c d F (fun _ => a) b) : Response c d F a b :=
  ⟨_,tendsto_const_nhds,h⟩

theorem Response.add (hf : Response c d F a b) (hg : Response c d G u w) :
    Response c d (fun t x => F t x + G t x) (a+u) (b+w) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hu,hg⟩ := hg
  exact ⟨_,ha.add hu,hf.add hg⟩

theorem Response.smul (hf : Response c d F a b) (u : ℝ) :
    Response c d (fun t x => u * F t x) (u*a) (u*b) := by
  obtain ⟨A,ha,hf⟩ := hf
  exact ⟨_,ha.const_mul _,hf.smul u⟩

theorem Response.mul (hf : Response c d F a b) (hg : Response c d G u w) (hc : 0 < c) :
    Response c d (fun t x => F t x * G t x) (a*u) (u*b+a*w) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hu,hg⟩ := hg
  exact ⟨_,ha.mul hu,hf.mul hg hc ha hu⟩

theorem Response.sum {ι : Type*} (s : Finset ι) {G : ι → ℝ → ℝ → ℝ}
    {U V : ι → ℝ} (h : ∀ i, Response c d (G i) (U i) (V i)) :
    Response c d (fun t x => ∑ i ∈ s, G i t x) (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  choose A hA hg using h
  exact ⟨_,tendsto_finsetSum s fun i _ => hA i,Lead.sum s hg⟩

end
end HeatKernel.FirstFoot.FootCurvature
