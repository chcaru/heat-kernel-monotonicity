/-
Global point symmetries. The metric reversal identity is only required
for short distances. Its midpoint implication is derived below.
-/
import PolarHeat.UniqueContinuation

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {a b : A} {x y : X} {f : A → X} {r : ℝ}


structure Symmetries (X : Type*) [MetricSpace X] where
  flip : X → X → X
  isometry : ∀ x, Isometry (flip x)
  varies : ∀ y, Continuous (fun x => flip x y)
  r : ℝ
  positive : 0 < r
  unique : ShortUnique X r
  opposite : ∀ x y, dist x y < r → dist y (flip x y) = 2 * dist x y

namespace Symmetries
variable (S : Symmetries X)

@[simp] lemma center (x : X) : S.flip x x = x := by
  have he := S.opposite x x (by simpa using S.positive)
  simpa [dist_comm x] using he

@[simp] lemma distance (x y : X) : dist x (S.flip x y) = dist x y :=
  calc
    _ = dist (S.flip x x) (S.flip x y) := by rw [S.center]
    _ = _ := (S.isometry x).dist_eq _ _

lemma reverse (x y z : X) (hp : 2*dist x y < S.r) (he : dist x z = dist x y)
    (hd : dist y z = 2*dist x y) : S.flip x y = z :=
  S.unique.opposite y x _ _ _ hp (dist_comm ..) (S.distance x y)
    (S.opposite x y (by linarith [S.positive])) he hd

lemma involution (hj : Joined X) (x : X) : Function.Involutive (S.flip x) := by
  suffices (S.flip x ∘ S.flip x) = id from fun y => congrFun this y
  refine LocalMetric.unique hj (half_pos S.positive) (S.unique.shrink (half_le_self S.positive.le))
    (fun a b _ => ((S.isometry x).comp (S.isometry x)).dist_eq a b) (fun _ _ _ => rfl) x ?_
  intro y hy
  change S.flip x (S.flip x y) = y
  apply S.reverse
  · rw [S.distance];linarith
  · rw [S.distance]
  rw [S.distance,dist_comm,S.opposite x y (by linarith [S.positive])]

set_option maxHeartbeats 600000 in
lemma midpoint {γ : ℝ → X} (h : Segment γ) : S.flip (γ (1/2)) (γ 0) = γ 1 := by
  let F (t : ℝ) := S.flip (γ (1/2)) (γ ((1-t)/2))
  let G (t : ℝ) := γ ((1+t)/2)
  let d := dist (γ 0) (γ 1) / 2
  have h₁ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (1-t)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₂ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (1+t)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hf {s t} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : s ≤ t) :
      dist (F s) (F t) = (t-s)*d := by
    rw [show F s = _ from rfl,show F t = _ from rfl,(S.isometry _).dist_eq,dist_comm,
      LocalFlats.advance h (h₁ ht) (h₁ hs) (by linarith)]
    unfold d;ring
  have hg {s t} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : s ≤ t) :
      dist (G s) (G t) = (t-s)*d := by
    rw [show G s = _ from rfl,show G t = _ from rfl,LocalFlats.advance h (h₂ hs) (h₂ ht)
      (by linarith)]
    unfold d;ring
  have he : ∀ t ∈ Set.Icc (0:ℝ) 1, F t = G t := by
    obtain ⟨u,hp,-,hu⟩ := scale_step S.positive (2*d)
    refine scaled_induction hp ?_ ?_
    · intro t ht ht'
      have hx : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
      have hd : dist (γ (1/2)) (γ ((1-t)/2)) = t*d := by
        rw [dist_comm,LocalFlats.advance h (h₁ ht) hx (by linarith [ht.1])]
        unfold d;ring
      apply S.reverse
      · rw [hd]
        have h0 : 0 ≤ d := div_nonneg dist_nonneg two_pos.le
        nlinarith [mul_le_mul_of_nonneg_right ht' h0]
      · rw [hd,LocalFlats.advance h hx (h₂ ht) (by linarith [ht.1])]
        unfold d;ring
      rw [hd,LocalFlats.advance h (h₁ ht) (h₂ ht) (by linarith [ht.1])]
      unfold d;ring
    intro t ht hl ha hb
    have h3 : t-2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
    have h4 : t-u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
    apply S.unique.opposite (F (t-2*u)) (F (t-u)) _ _ _ (show 2*(u*d) < S.r by linarith [S.positive])
    · rw [hf h3 h4 (by linarith)];ring
    · rw [hf h4 ht (by linarith),sub_sub_cancel]
    · rw [hf h3 ht (by linarith),sub_sub_cancel,mul_assoc]
    · rw [hb,hg h4 ht (by linarith),sub_sub_cancel]
    rw [ha,hg h3 ht (by linarith),sub_sub_cancel,mul_assoc]
  simpa [F,G] using he 1 (by simp)

end Symmetries
end
end PolarHeat
