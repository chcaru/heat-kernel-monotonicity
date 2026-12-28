/-
Weighted second derivative at a point, in divergence form. The transfer
identity uses products only, so it holds even where the density vanishes.
-/
import ClassicalGroups.Entire

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

structure FluxAt (W f : ℝ → ℝ) (l x : ℝ) : Prop where
  diff : Differentiable ℝ f
  flux : HasDerivAt (fun y => W y * deriv f y) l x

namespace FluxAt

variable {W f g : ℝ → ℝ} {a b x : ℝ}

theorem mk' {d : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (d y) y)
    (he : HasDerivAt (fun y => W y * d y) a x) : FluxAt W f a x :=
  ⟨fun y => (hd y).differentiableAt, by simp_rw [fun y => (hd y).deriv]; exact he⟩

theorem add (hf : FluxAt W f a x) (hg : FluxAt W g b x) :
    FluxAt W (fun y => f y + g y) (a + b) x := by
  refine ⟨hf.diff.fun_add hg.diff,?_⟩
  have h (y : ℝ) : deriv (fun u => f u + g u) y = deriv f y + deriv g y :=
    ((hf.diff y).hasDerivAt.fun_add (hg.diff y).hasDerivAt).deriv
  simp_rw [h,mul_add]
  exact hf.flux.fun_add hg.flux

theorem smul (hf : FluxAt W f a x) (c : ℝ) :
    FluxAt W (fun y => c * f y) (c * a) x := by
  refine ⟨hf.diff.const_mul c,?_⟩
  have h (y : ℝ) : deriv (fun u => c * f u) y = c * deriv f y :=
    ((hf.diff y).hasDerivAt.const_mul c).deriv
  simp_rw [h,mul_left_comm (W _) c]
  exact hf.flux.const_mul _

theorem scale (hf : FluxAt W f a x) (c : ℝ) :
    FluxAt (fun y => c * W y) f (c * a) x := by
  refine ⟨hf.diff,?_⟩
  simp_rw [mul_assoc]
  exact hf.flux.const_mul _

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, FluxAt W (F i) (l i) x) :
    FluxAt W (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, l i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨differentiable_const _, by simp; exact hasDerivAt_const _ _⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem transfer (hf : FluxAt W f a x) (hg : FluxAt W (fun y => f y * g y) b x)
    (h : Differentiable ℝ g) :
    FluxAt (fun y => W y * f y ^ 2) g (f x * b - (f x * g x) * a) x := by
  refine ⟨h,?_⟩
  let F := fun y => f y * g y
  have he : (fun y => W y * f y ^ 2 * deriv g y) =
      fun y => f y * (W y * deriv F y) - F y * (W y * deriv f y) := by
    funext y
    unfold F
    rw [((hf.diff y).hasDerivAt.fun_mul (h y).hasDerivAt).deriv]
    ring
  rw [he]
  refine (((hf.diff x).hasDerivAt.fun_mul hg.flux).fun_sub
    ((hg.diff x).hasDerivAt.fun_mul hf.flux)).congr_deriv ?_
  ring

end FluxAt

variable {r : ℕ}

def slice (f : Coord r → ℝ) (x : Coord r) (i : Fin r) (s : ℝ) := f (Function.update x i s)

def FluxEq (W f L : Coord r → ℝ) :=
  ∀ x, ∃ l : Coord r, (∀ i, FluxAt (slice W x i) (slice f x i) (l i) (x i)) ∧ ∑ i, l i = L x

def lap (W f : Coord r → ℝ) (x : Coord r) :=
  ∑ i, deriv (fun s => slice W x i s * deriv (slice f x i) s) (x i)

theorem FluxEq.laplacian {W f L : Coord r → ℝ} (h : FluxEq W f L) (x : Coord r) :
    lap W f x = L x := by
  obtain ⟨l,hl,he⟩ := h x
  exact (sum_congr rfl fun i _ => (hl i).flux.deriv).trans he


@[fun_prop] theorem update_diff (x : Coord r) (i : Fin r) :
    Differentiable ℝ (Function.update x i) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  simp [Function.update_of_ne h]

namespace FluxEq

variable {W f g L M : Coord r → ℝ}

theorem smul (h : FluxEq W f L) (c : ℝ) :
    FluxEq W (fun x => c * f x) (fun x => c * L x) := by
  intro x
  obtain ⟨l,hl,he⟩ := h x
  exact ⟨fun i => c * l i,fun i => (hl i).smul c, by rw [← mul_sum,he]⟩

theorem sum {ι : Type*} {s : Finset ι} {F l : ι → Coord r → ℝ}
    (h : ∀ i, FluxEq W (F i) (l i)) :
    FluxEq W (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, l i x) := by
  intro x
  choose a ha he using fun i => h i x
  exact ⟨fun j => ∑ i ∈ s, a i j,
    fun j => FluxAt.sum (F := fun i => slice (F i) x j) (fun i _ => ha i j),
    by rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => he i⟩

theorem transfer (hf : FluxEq W f L) (hg : FluxEq W (fun x => f x * g x) M)
    (h : Differentiable ℝ g) :
    FluxEq (fun x => W x * f x ^ 2) g (fun x => f x * M x - f x * g x * L x) := by
  intro x
  obtain ⟨l,hl,el⟩ := hf x
  obtain ⟨m,hm,em⟩ := hg x
  refine ⟨fun i => f x * m i - f x * g x * l i, ?_,?_⟩
  · intro i
    have hh : Differentiable ℝ (slice g x i) := by
      apply h.comp
      fun_prop
    have ht := (hl i).transfer (g := slice g x i) (hm i) hh
    simp only [slice,Function.update_eq_self] at ht
    exact ht
  · rw [sum_sub_distrib,← mul_sum,← mul_sum,el,em]

end FluxEq
end
end HeatKernel.ClassicalGroups
