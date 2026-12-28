/-
Removing the sine factor by continuity, including the deepest wall.
-/
import ClassicalGroups.BridgeRescale

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def scaledValue (b : Fin n) (T : ℝ) (x : Vec n) := Turns.scale n T * value b T x

theorem inside_le (b : Fin n) (ht : 0 < t) (hu : t ≤ T)
    (h : Alcove x) (hi : Inside x) :
    scaledValue b t x ≤ exp ((T-t)*sq x) * scaledValue b T x := by
  have he : span (T/t) (T-t) (1/t) = 1 := by rw [span];field_simp;ring
  have p : Panel (T/t) (T-t) (1/t) := ⟨by positivity,sub_nonneg.mpr hu,he.ge⟩
  have hy : reduce 1 x = x := by ext;simp [reduce]
  have hh := estimate p (Fin.pos b) h
  rw [solution,he,hy,one_div,one_div,inv_inv,mul_one,
    show T/t/t⁻¹ = T by field_simp,one_pow,one_mul,div_one,regular b h hi ht,
    regular b h hi (ht.trans_le hu),mul_left_comm (exp _)] at hh
  exact le_of_mul_le_mul_left hh (normal_pos hi)

def perturbation (n : ℕ) : Vec n := fun i => -(i.val:ℝ) / n
def blend (x : Vec n) (s : ℝ) :=
  fun i => (1-s)*x i + s*centered (perturbation n) i

theorem enter_interior (h : Alcove x) (ht : 0 < t) (hu : t < 1) :
    Alcove (blend x t) ∧ Inside (blend x t) := by
  have hh : Inside (blend x t) := by
    intro i j hij
    have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos i
    have he : (i.val:ℝ) < j.val := by exact_mod_cast hij
    have hl : (j.val:ℝ) < n := by exact_mod_cast j.isLt
    have hx : ((j.val:ℝ)-i.val)/n ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr he) hn,(div_lt_one hn).mpr
        (by linarith [(Nat.cast_nonneg (α:=ℝ) i.val)])⟩
    rw [blend,blend,show (1-t)*x i + t*centered (perturbation n) i -
      ((1-t)*x j + t*centered (perturbation n) j) = (1-t)*(x i-x j) + t*(((j.val:ℝ)-i.val)/n) by
        simp only [centered,perturbation];ring]
    constructor <;> nlinarith [hx.1,hx.2,(h.2 i j hij).1,(h.2 i j hij).2]
  refine ⟨⟨?_,fun i j h => Set.Ioo_subset_Icc_self (hh _ _ h)⟩,hh⟩
  simp only [blend,sum_add_distrib,← mul_sum,h.1,centered,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases n.eq_zero_or_pos with h|h
  · subst n; simp
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)];ring

theorem scaled_cont (b : Fin n) (ht : 0 < T) :
    Continuous (scaledValue b T) := by
  have h := ((Weyl.density_cont (Fin.pos b) (ShortTime.flip_pos ht)).comp (Weyl.groupPoint_cont b))
  exact h.const_mul (Turns.scale n T)

theorem on_closure (b : Fin n) (ht : 0 < t) (hu : t ≤ T) (h : Alcove x) :
    scaledValue b t x ≤ exp ((T-t)*sq x) * scaledValue b T x := by
  have he : Tendsto (blend x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hh : Continuous (blend x) := by
      apply continuous_pi
      intro i; simp only [blend];fun_prop
    simpa only [show blend x 0 = x by ext;simp [blend]] using
      (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hc : Continuous (fun u : Vec n => exp ((T-t)*sq u)) := by unfold sq;fun_prop
  refine le_of_tendsto_of_tendsto (((scaled_cont b ht).tendsto x).comp he)
    (((hc.mul (scaled_cont b (ht.trans_le hu))).tendsto x).comp he) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
  obtain ⟨ha,hb⟩ := enter_interior h hs.1 hs.2
  exact inside_le b ht hu ha hb
end
end HeatKernel.FirstFoot.Bridge
