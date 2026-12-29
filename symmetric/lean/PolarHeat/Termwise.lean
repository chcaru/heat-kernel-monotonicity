/-
Time and space differentiation of the Gaussian series, with all
norm dominations stated on open parameter intervals.
-/
import PolarHeat.Envelope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (L : Submodule ℤ V) [DiscreteTopology L] {s : ℝ} {v u : V}

def flow (s : ℝ) (v x : V) := ∑' z : L, A s v (x - z)

def slope (s : ℝ) (v u x : V) := ∑' z : L, B s v u (x - z)

def curvature (s : ℝ) (v u x : V) := ∑' z : L, C s v u (x - z)

def changeRate (s : ℝ) (v x : V) := ∑' z : L, T s v (x - z)

lemma flow_eq (hs : 0 < s) (v x : V) :
    dtheta L s x v = 2 * s * flow L s v x := by
  simp only [dtheta_apply L hs, flow, A, neg_mul, tsum_neg, mul_neg]

lemma sumA (hs : 0 < s) (hv : ‖v‖ ≤ 1) (x : V) :
    Summable fun z : L => A s v (x - z) :=
  Summable.of_norm_bounded (major_sum L hs ‖x‖ 1) fun z =>
    boundA hs le_rfl (x := x) le_rfl hv (z : V)

lemma sumT (hs : 0 < s) (hv : ‖v‖ ≤ 1) (x : V) :
    Summable fun z : L => T s v (x - z) :=
  Summable.of_norm_bounded (major_sum L hs ‖x‖ 3) fun z =>
    boundT hs le_rfl (x := x) le_rfl hv (z : V)

lemma sumB (hs : 0 < s) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (x : V) :
    Summable fun z : L => B s v u (x - z) :=
  Summable.of_norm_bounded ((major_sum L hs ‖x‖ 0).add ((major_sum L hs ‖x‖ 2).mul_left (2*s)))
    fun z => boundB hs (x := x) le_rfl hv hu (z : V)

lemma sumC (hs : 0 < s) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (x : V) :
    Summable fun z : L => C s v u (x - z) :=
  Summable.of_norm_bounded (((major_sum L hs ‖x‖ 1).mul_left (6*s)).add
    ((major_sum L hs ‖x‖ 3).mul_left (4*s^2)))
    fun z => boundC hs (x := x) le_rfl hv hu (z : V)

lemma flow_time (hs : 0 < s) (hv : ‖v‖ ≤ 1) (x : V) :
    HasDerivAt (fun a => flow L a v x) (changeRate L s v x) s :=
  hasDerivAt_tsum_of_isPreconnected
    (g := fun z : L => fun a => A a v (x - z))
    (g' := fun z : L => fun a => T a v (x - z))
    (major_sum L (half_pos hs) ‖x‖ 3) isOpen_Ioi isPreconnected_Ioi
    (fun _ _ _ => time ..)
    (fun z _ ha => boundT (half_pos hs) (le_of_lt ha) (x := x) le_rfl hv (z : V))
    (half_lt_self hs) (sumA L hs hv x) (half_lt_self hs)

omit [FiniteDimensional ℝ V] in
private lemma line_le (x : V) {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (hu : ‖u‖ ≤ 1) :
    ‖x + a • u‖ ≤ ‖x‖ + 1 := by
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (abs_le.mpr ⟨ha.1.le, ha.2.le⟩)


lemma flow_first (hs : 0 < s) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (x : V) {a : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => flow L s v (x + t • u)) (slope L s v u (x + a • u)) a := by
  let R := ‖x‖ + 1
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun z : L => fun t => A s v (x + t • u - z))
    (g' := fun z : L => fun t => B s v u (x + t • u - z))
    ((major_sum L hs R 0).add ((major_sum L hs R 2).mul_left (2*s))) isOpen_Ioo isPreconnected_Ioo
    ?_ (fun z _ ht => boundB hs (line_le x ht hu) hv hu (z : V)) ha (sumA L hs hv _) ha
  intro z t _
  simp_rw [add_sub_right_comm x]
  exact first ..

lemma flow_second (hs : 0 < s) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (x : V) :
    HasDerivAt (fun t : ℝ => slope L s v u (x + t • u)) (curvature L s v u x) 0 := by
  let R := ‖x‖ + 1
  have hh : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  have he : HasDerivAt (fun t : ℝ => slope L s v u (x + t • u))
      (curvature L s v u (x + (0 : ℝ) • u)) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun z : L => fun t => B s v u (x + t • u - z))
      (g' := fun z : L => fun t => C s v u (x + t • u - z))
      (((major_sum L hs R 1).mul_left (6*s)).add ((major_sum L hs R 3).mul_left (4*s^2)))
      isOpen_Ioo isPreconnected_Ioo ?_
      (fun z _ ht => boundC hs (line_le x ht hu) hv hu (z : V)) hh (sumB L hs hv hu _) hh
    intro z t _
    simp_rw [add_sub_right_comm x]
    exact second ..
  simpa using he
end
end PolarHeat.Gaussian
