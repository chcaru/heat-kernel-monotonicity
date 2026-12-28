/-
Maximum comparison after the lattice summation. The initial singular image cancels term by term.
-/
import ClassicalGroups.BridgeTruncations

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


variable {l : ℝ}

theorem uniform (p : Panel a c T) (hn : 0 < n) (hl : 0 < l) :
    TendstoUniformlyOn (fun s : Finset (Fiber n 0) => quotient (cut a c s))
      (fun z => ∑' v : Fiber n 0, quotient (diff a c v) z) atTop (slab n l T) := by
  have hh := (total_sum hn a p.pos).div_const (weight n l)
  have he : (fun s : Finset (Fiber n 0) => quotient (cut a c s)) =
      fun s z => ∑ v ∈ s, quotient (diff a c v) z := by
    ext; rw [quotient,cut,sum_div];rfl
  rw [he]
  refine tendstoUniformlyOn_tsum (f := fun v : Fiber n 0 => quotient (diff a c v)) hh ?_
  rintro v ⟨u,y⟩ ⟨⟨hu,ht⟩,hy⟩
  have hu' : l ≤ u := hu
  have hp : 0 < u := hl.trans_le hu
  simp only [quotient,norm_div,Real.norm_eq_abs,
    abs_of_pos (show 0 < weight n u by unfold weight;positivity)]
  refine div_le_div₀ (total_nn a T v) ?_ (by unfold weight;positivity)
    (pow_le_pow_left₀ hl.le hu' _)
  exact (diff_bound p hn hp ht hy v).trans (mul_le_of_le_one_left (total_nn _ _ _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (rate_pos hn hp).le)))

theorem comparison (p : Panel a c T) (hn : 0 < n)
    (U : Field n) (hh : ∀ t ∈ Set.Ioc (0:ℝ) T, ∀ y, Alcove y →
      HasSum (fun v : Fiber n 0 => diff a c v t y) (U t y))
    (hb : ∀ t ∈ Set.Ioc (0:ℝ) T, ∀ y, Alcove y → ¬Inside y → U t y ≤ 0)
    (hx : Alcove x) : U T x ≤ 0 := by
  have hp := p.pos
  suffices U T x / weight n T ≤ 0 by
    rwa [div_le_iff₀ (by unfold weight;positivity),zero_mul] at this
  refine le_of_forall_pos_le_add ?_
  intro ε he
  obtain ⟨l,hl,hg⟩ := starting p hn he
  rw [zero_add]
  apply le_of_tendsto ((hh T ⟨hp,le_rfl⟩ x hx).div_const (weight n T))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform p hn hl.1) ε he] with s hs
  rw [← sum_div]
  refine max_principle hn hl.1 hl.2 (cut_solution a c s) (centerable a c s)
    (cut_continuous _ _ _ hl.1) he.le ?_ hx
  rintro u hu y hy (rfl|hi)
  · exact hg s y hy
  have ht : 0 < u := hl.1.trans_le hu.1
  have hh' := hs (u,y) ⟨hu,hy⟩
  have ha := (hh u ⟨ht,hu.2⟩ y hy).div_const (weight n u)
  change HasSum (fun v => quotient (diff a c v) (u,y)) _ at ha
  rw [ha.tsum_eq,Real.dist_eq,abs_lt] at hh'
  linarith [div_nonpos_of_nonpos_of_nonneg (hb u ⟨ht,hu.2⟩ y hy hi)
    (by unfold weight;positivity : 0 ≤ weight n u)]
end
end HeatKernel.FirstFoot.Bridge
