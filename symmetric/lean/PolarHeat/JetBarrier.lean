/-
No loss in the exponential decay rate of any fixed derivative given subexponential bounds at all orders.
-/
import PolarHeat.JetRates

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

namespace Spectrum
variable (D : Spectrum V ι) [FiniteDimensional ℝ V]

/-- A discrete parabolic barrier on orders 0 through N. Averaging the
two neighbors gains twice the time increment in each internal row. -/
def barrier (N k n : ℕ) (δ e : ℝ) :=
  ((k:ℝ)/2 - n*(2*(N:ℝ)-n))*δ - e

/-- Both the source and the scalar weight may depend on time. -/
def field (S : ℝ → Spectrum V ι) (w : ℝ → ℝ) (l : List V) (t : ℝ) (x : V) :=
  w t * ((S t).jet l).profile t x

variable (S : ℝ → Spectrum V ι) (w : ℝ → ℝ)

lemma field_along (l : List V) (v : V) (t : ℝ) (ht : 0 < t) (y : V) (s : ℝ) :
    HasDerivAt (fun r => field S w l t (y+r • v)) (field S w (v::l) t (y+s • v)) s :=
  (((S t).jet l).along v t ht y s).const_mul (w t)

lemma propagate_family {N : ℕ} {δ e : ℝ} (hd : 0 < δ)
    (h0 : LocalRate (field S w []) x ((N:ℝ)^2*δ-e))
    (hj : ∀ l, LocalRate (field S w l) x (-e))
    (k : ℕ) (hk : k ≤ 2*N^2) (l : List V) (hl : l.length ≤ N) :
    LocalRate (field S w l) x (barrier N k l.length δ e) := by
  induction k generalizing l with
  | zero =>
    apply (hj l).weaken
    have h : (l.length:ℝ) ≤ N := by exact_mod_cast hl
    have h' : 0 ≤ (l.length:ℝ)*(2*(N:ℝ)-l.length)*δ :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hd.le
    unfold barrier
    push_cast
    linarith
  | succ k ih =>
    have ht : (k:ℝ)+1 ≤ 2*(N:ℝ)^2 := by exact_mod_cast hk
    have h' : (k:ℝ)/2+1/2 ≤ (N:ℝ)^2 := by linarith
    have H := mul_le_mul_of_nonneg_right h' hd.le
    rcases eq_or_lt_of_le hl with he|he
    · apply (hj _).weaken
      rw [he,barrier]
      push_cast
      linarith
    cases l with
    | nil =>
      apply h0.weaken
      simp only [barrier,List.length_nil]
      push_cast
      linarith
    | cons v l =>
      have hk' := Nat.le_of_succ_le hk
      have ha := ih hk' l (by simp only [List.length_cons] at he;omega)
      have hb := ih hk' (v::v::l) (by simp only [List.length_cons] at he ⊢;omega)
      simp only [List.length_cons] at hb ⊢
      refine ha.interpolate hb v (field_along S w l v) (field_along S w (v::l) v) ?_ ?_
      · have ht' : (l.length:ℝ)+1 < N := by exact_mod_cast he
        unfold barrier
        push_cast
        linarith [mul_pos (sub_pos.mpr ht') hd]
      · unfold barrier
        push_cast
        linarith

theorem sharp_family (hc : 0 < c) (h0 : ∀ e : ℝ, 0 < e → LocalRate (field S w []) x (c-e))
    (hj : ∀ l, ∀ e : ℝ, 0 < e → LocalRate (field S w l) x (-e))
    (l : List V) (e : ℝ) (he : 0 < e) : LocalRate (field S w l) x (c-e) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (l.length:ℝ) (4*l.length*c/e))
  have hm := (max_lt_iff.mp hN).1
  have hu := (div_lt_iff₀ he).mp (max_lt_iff.mp hN).2
  have hp : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hL : l.length ≤ N := by exact_mod_cast hm.le
  have hd : 0 < c/(N:ℝ)^2 := by positivity
  have h := propagate_family S w hd (x := x) (N := N) (e := e/2)
    (by rw [mul_div_cancel₀ _ (by positivity)]; exact h0 _ (half_pos he))
    (fun w => hj w _ (half_pos he)) _ le_rfl l hL
  apply h.weaken
  unfold barrier
  push_cast
  field_simp
  linarith [mul_lt_mul_of_pos_left hu hp,mul_nonneg (sq_nonneg (l.length:ℝ)) hc.le]

lemma field_one (l : List V) : field (fun _ => D) (fun _ => 1) l = (D.jet l).profile := by
  funext t y
  simp only [field,one_mul]

theorem sharp (hc : 0 < c) (h0 : ∀ e : ℝ, 0 < e → LocalRate D.profile x (c-e))
    (hj : ∀ l, ∀ e : ℝ, 0 < e → LocalRate (D.jet l).profile x (-e))
    (l : List V) (e : ℝ) (he : 0 < e) : LocalRate (D.jet l).profile x (c-e) := by
  simpa only [field_one] using sharp_family (x := x) (fun _ => D) (fun _ => 1) hc
    (by simpa only [field_one,jet] using h0)
    (by simpa only [field_one] using hj) l e he

end Spectrum
end
end PolarHeat
