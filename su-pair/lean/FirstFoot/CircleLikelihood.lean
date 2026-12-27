/-
Total positivity of order two for the reflected, periodized powers.
A reversed likelihood ratio would persist at every higher power,
where exponential concentration makes it impossible.
-/
import FirstFoot.CircleDecay

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T a b x y u : ℝ} {p : ℕ}

theorem no_reversal (ht : 0 < T) (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ T) (hu : 0 < u)
    (h1 : 0 < pairP T b p x-u*pairP T a p x)
    (h2 : pairP T b p y-u*pairP T a p y < 0) : False := by
  let f := fun j t => pairP T b j t-u*pairP T a j t
  let δ := min (p*f p x) (-(p*f p y))
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hd : 0 < δ := lt_min (mul_pos hp0 h1) (neg_pos.mpr (mul_neg_of_pos_of_neg hp0 h2))
  have hs : δ ≤ p*f p x := min_le_left _ _
  have ht' : p*f p y ≤ -δ := le_neg.mpr (min_le_right _ _)
  have hf := (pair_chain ht b).sub_mul (pair_chain ht a) u
  have hprop := hf.propagate hp hx hxy hy hd hs ht'
  let d := (b-a)/2
  have hpos : 0 < d := half_pos (sub_pos.mpr hab)
  have hl := (decay hpos (4*K T 1 0)).eventually (eventually_lt_nhds hd)
  have hr := (decay hpos (u*(4*K T 1 0))).eventually (eventually_lt_nhds hd)
  obtain ⟨j,hj,hj1,hj2⟩ := ((eventually_ge_atTop p).and (hl.and hr)).exists
  obtain ⟨s,t,h0,hst,hT,h3,h4⟩ := hprop (j+1) (by omega)
  have hj0 : (0:ℝ) < ↑(j+1:ℕ) := by positivity
  rcases le_total s ((a+b)/2) with h|h
  · have he := pair_far ht hpos (show s ∈ Icc 0 T from ⟨h0,hst.le.trans hT⟩)
      (show b ∈ Icc 0 T from ⟨ha.trans hab.le,hb⟩)
      (show d ≤ |s-b| by unfold d; linarith [neg_le_abs (s-b)]) j
    have hg := mul_le_mul_of_nonneg_left he hj0.le
    have hl' := mul_pos hj0 (mul_pos hu (pair_pos ht (by omega : 1 ≤ j+1) a s))
    linarith only [hg,h3,hj1,hl']
  · have he := pair_far ht hpos (show t ∈ Icc 0 T from ⟨h0.trans hst.le,hT⟩)
      (show a ∈ Icc 0 T from ⟨ha,hab.le.trans hb⟩)
      (show d ≤ |t-a| by unfold d; linarith [le_abs_self (t-a)]) j
    have hg := mul_le_mul_of_nonneg_left he (mul_pos hj0 hu).le
    have hr' := mul_pos hj0 (pair_pos ht (by omega : 1 ≤ j+1) b t)
    linarith only [hg,h4,hj2,hr']

theorem pair_likelihood (ht : 0 < T) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    MonotoneOn (fun t => pairP T b p t/pairP T a p t) (Icc 0 T) := by
  intro x hx y hy hxy
  dsimp only
  rcases hab.eq_or_lt with h | h
  · subst b
    rw [div_self (pair_pos ht hp a x).ne', div_self (pair_pos ht hp a y).ne']
  rcases hxy.eq_or_lt with he | he
  · subst y
    exact le_rfl
  by_contra! hn
  obtain ⟨u,hu1,hu2⟩ := exists_between hn
  have hu := (div_pos (pair_pos ht hp b y) (pair_pos ht hp a y)).trans hu1
  rw [div_lt_iff₀ (pair_pos ht hp a y)] at hu1
  rw [lt_div_iff₀ (pair_pos ht hp a x)] at hu2
  exact no_reversal ht hp ha h hb hx.1 he hy.2 hu (sub_pos.mpr hu2) (sub_neg.mpr hu1)

/-- The two images about a given site, without division by two. -/
def J (T c a x : ℝ) := K T c (x+a)+K T c (x-a)

theorem pair_one (T a x : ℝ) : pairP T a 1 x = 2*J T 1 a x := by
  have hs (t : ℝ) : powers T 1 t = 2*K T 1 t := by
    simp only [powers,wrapped,pulse,pow_one,K,tsum_mul_left]
  rw [pairP,hs,hs,J,mul_add]

theorem J_likelihood (ht : 0 < T) (ha : 0 ≤ a) (ha' : a ≤ T) :
    MonotoneOn (fun t => J T 1 a t/K T 1 t) (Icc 0 T) := by
  intro x hx y hy hxy
  have h := pair_likelihood ht (le_refl 1) le_rfl ha ha' hx hy hxy
  simp only [pair_one, show ∀ z, J T 1 0 z = 2*K T 1 z by intro z; simp [J,two_mul]] at h
  have hp := at_one.Kpos ht x
  have hq := at_one.Kpos ht y
  field_simp at h ⊢
  linarith only [h]

end
end HeatKernel.FirstFoot.Circle
