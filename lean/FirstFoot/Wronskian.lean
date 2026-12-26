/-
Division of the bilinear adjacent-minor identity in the first annulus.
-/
import FirstFoot.LaurentInverse
import FirstFoot.MinorIdentity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

namespace Laurent

theorem ct_slide (f g : ℤ → ℝ) (k : ℤ) : ct f (fun i => g (k+i)) = conv f g k := by
  simp only [ct,conv,zero_add,sub_eq_add_neg]

theorem Family.expand {F : ℤ → ℤ → ℝ} (h : Family F)
    {f : ℤ → ℝ} (hf : Summable f) (k : ℤ) :
    HasSum (fun i => conv (F i) f k) (conv (fun j => ∑' i, F i j) f k) := by
  have hs : Summable fun i => f (k+i) := (Equiv.addLeft k).summable_iff.mpr hf
  simpa only [ct_slide] using h.ct_sum_left hs

def wronskian (P B : ℤ → ℝ) := conv P P + conv P (D B) - conv (D P) B

theorem divide {n : ℕ} {T c : ℝ} {X B : ℤ → ℝ}
    (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c)
    (hb : Summable B) (hd : Summable (D B)) {a : ℝ} (p : IntegerLaw)
    (hw : wronskian (base (hr.bits ht c)) B = a • p.mass) :
    base (hr.bits ht c) + D B + conv (logarithm X c) B =
      (a / scale (hr.bits ht c)) • ((hr.poles ht hi).plus p).mass := by
  let u := hr.bits ht c
  let r := hr.poles ht hi
  have hu := base_sum u
  have hs := scale_pos hr ht hi
  have hr' := r.probability.summable
  have hl := logarithm_sum hr ht hi
  have hi' : conv (base u) r.mass = scale u • point.mass := reciprocal hr ht hi
  have hh : Summable (base u + D B) := hu.add hd
  have hh' : Summable (base u + D B + conv (logarithm X c) B) := hh.add (conv_summable hl hb)
  apply conv_cancel hs hu hr' hh'
    ((r.plus p).probability.summable.mul_left _) hi'
  calc
    _ = wronskian (base u) B := by
      rw [conv_add hu hh (conv_summable hl hb),conv_add hu hu hd,
        ← conv_assoc hu hl hb,conv_comm (base u) (logarithm X c)]
      have he : conv (logarithm X c) (base u) = -D (base u) := D_base hr ht hi
      rw [he,neg_conv,wronskian,sub_eq_add_neg]
    _ = a • p.mass := hw
    _ = conv (base u) ((a / scale u) • conv r.mass p.mass) := by
      rw [conv_smul,← conv_assoc hu hr' p.probability.summable,hi',smul_conv,conv_one,
        smul_smul,div_mul_cancel₀ _ hs.ne']

end Laurent

open Laurent

namespace Motion

variable {n m r : ℕ} {T : ℝ} (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r)
  (ht : 0 < T)

def normalization := Laurent.scale ((M.chart_row T ht).toOrderedLift.bits ht (M.first T))

theorem normalization_pos (M : Motion n (slot+1)) (ht : 0 < T) : 0 < M.normalization ht :=
  scale_pos (M.chart_row T ht).toOrderedLift ht (M.inside ht)

/-- A coefficient equation among the three entire products and a centered
derivative. No division, regular part or geometric series occurs here. -/
def AdjacentMinor (B : ℤ → ℝ) (b : ℝ) :=
  wronskian (M.P ht) B = b • ((M.triple Y Z ht).H.plus (M.triple Y Z ht).V).mass

theorem minor {B : ℤ → ℝ} {b : ℝ} (hb : 0 < b) (hz : B 0 = 0)
    (hs : Summable B) (hd : Summable (Laurent.D B)) (hw : M.AdjacentMinor Y Z ht B b) :
    M.MinorIdentity Y Z ht B (b / M.normalization ht) := by
  refine ⟨div_pos hb (M.normalization_pos ht),hz,hs,hd,fun k => ?_⟩
  have he : M.P ht + Laurent.D B + conv (logarithm (M.chart.X T) (M.first T)) B =
      M.Q Y Z ht (b / M.normalization ht) :=
    divide (M.chart_row T ht).toOrderedLift ht (M.inside ht) hs hd
      ((M.triple Y Z ht).H.plus (M.triple Y Z ht).V) hw
  rw [← he,Pi.add_apply,Pi.add_apply,show ∀ a b c : ℝ, a + b + c - a - b = c by
    intros; ring]
  exact Family.expand (F := tail (M.chart.X T) (M.first T))
    (all_sum (M.chart_row T ht).toOrderedLift ht (M.inside ht)) hs k

end Motion

end
end HeatKernel.FirstFoot
