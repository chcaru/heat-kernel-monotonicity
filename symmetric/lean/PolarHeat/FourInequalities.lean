/-
The twelve scalar inequalities in the rank-four sign table, including the possibly negative offset.
-/
import PolarHeat.FourColumns

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


variable {a b c d : ℝ}
def s12 (a b c d : ℝ) := symDiff a b + symDiff a c + symDiff a d
def l12 (a b c d : ℝ) := 3*symDiff a (b+c+d) + symDiff a (c+d-b) + symDiff a (b+d-c) + symDiff a (b+c-d)

def s13 (a b c d : ℝ) := symDiff a b + symDiff a c - 2*symDiff a d
def l13 (a b c d : ℝ) := 2*(2*symDiff a (b+c-d) - symDiff a (b+d-c) - symDiff a (c+d-b))

def s14 (a b c _d : ℝ) := symDiff a b - symDiff a c
def l14 (a b c d : ℝ) := 2*(symDiff a (b+d-c) - symDiff a (c+d-b))

def s23 (a b c d : ℝ) := rowU a b c d + rowU a c b d - 2*rowU a d b c
def l23 (a b c d : ℝ) := rowV a b c d + rowV a c b d - 2*rowV a d b c

def s24 (a b c d : ℝ) := rowU a b c d - rowU a c b d
def l24 (a b c d : ℝ) := rowV a b c d - rowV a c b d

def s34 (a b c d : ℝ) := 3*(cosec (c-d) - cosec (b-d)) - (cosec (c+d) - cosec (b+d)) - (symSum a b - symSum a c)
def l34 (a b c d : ℝ) := 4*(cosec (2*c) - cosec (2*b)) + 4*(symSum a (b+d-c) - symSum a (c+d-b))

theorem Inside.upper (h : Inside a b c d) :
    (0 ≤ s12 a b c d ∧ 0 ≤ l12 a b c d) ∧
    (0 ≤ s13 a b c d ∧ 0 ≤ l13 a b c d) ∧
    (0 ≤ s14 a b c d ∧ 0 ≤ l14 a b c d) := by
  obtain ⟨ha,hs,hb,hc,hd⟩ := h
  have h1 := diff_nonneg (u := d) hd.le (by linarith) ha.le
  have h2 := diff_mono (v := d) (by linarith) hc.le (by linarith) ha.le
  have h3 := diff_mono (v := c) (by linarith) hb.le (by linarith) ha.le
  have h4 := diff_nonneg (by linarith) hs ha.le
  have h5 := diff_mono (v := c+d-b) (u := b+d-c) (by linarith) (by linarith) (by linarith) ha.le
  have h6 := diff_mono (v := b+d-c) (u := b+c-d) (by linarith) (by linarith) (by linarith) ha.le
  have h7 := diff_mono (v := -(b+d-c)) (u := c+d-b) (by linarith) (by linarith) (by linarith) ha.le
  rw [diff_neg] at h7
  unfold s12 l12 s13 l13 s14 l14
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem Inside.lower (h : Inside a b c d) :
    (0 ≤ s23 a b c d ∧ 0 ≤ l23 a b c d) ∧
    (0 ≤ s24 a b c d ∧ 0 ≤ l24 a b c d) ∧
    (0 ≤ s34 a b c d ∧ 0 ≤ l34 a b c d) := by
  obtain ⟨ha,hs,hb,hc,hd⟩ := h
  have h1 := rowU_order ha.le hs hd (hd.trans hc) hb.le
  have h2 := rowV_order ha.le hs hd (hd.trans hc) hb.le
  have h3 := rowU_order ha.le (i := c) (k := b) (by linarith) (by linarith) hd hc.le
  have h4 := rowV_order ha.le (i := c) (k := b) (by linarith) (by linarith) hd hc.le
  rw [show rowU a d c b = rowU a d b c by unfold rowU;ring,
    show rowU a c d b = rowU a c b d by unfold rowU;ring] at h3
  rw [show rowV a d c b = rowV a d b c by unfold rowV;rw [add_comm c b],
    show rowV a c d b = rowV a c b d by unfold rowV;rw [add_comm d b]] at h4
  unfold s23 l23 s24 l24
  exact ⟨⟨by linarith,by linarith⟩,⟨sub_nonneg.mpr h1,sub_nonneg.mpr h2⟩,
    bottom_short ha.le hs hd hc hb.le,bottom_long ha.le hs hd hc hb.le⟩
end
end PolarHeat.PDE.Four
