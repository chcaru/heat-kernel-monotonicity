/-
Two orientations of an adjacent pair with canonical products.
-/
import FirstFoot.JetCanon

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Path (n : ℕ) where
  X : ℝ → ℤ → ℝ
  v : ℝ → ℤ → ℝ
  row : ∀ t, 0 < t → OrderedLift n t (X t)
  cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0)
  zero : ∀ i, X 0 i = 0
  velocity : ∀ i t, 0 < t → HasDerivAt (fun s => X s i) (v t i) t

variable {n m : ℕ} {t S R σ : ℝ} {X : Path n} {Y : Path m}

theorem Path.tail (X : Path n) (ht : 0 < t) : Tails (X.X t) := (X.row t ht).summable_odds ht

/-- The first path supplies the zero, the second its nonvanishing partner.
The sign gives the orientation of the heat equation. -/
def Coupled (X : Path n) (Y : Path m) (S R σ : ℝ) :=
  ∀ i, ∃ P Q, Flow σ P Q (fun s => X.v s i) ∧
    ∀ s (hs : 0 < s), AtRoot (X.tail hs) S i (P s) ∧
      AtValue (Y.tail hs) R (X.X s i) (Q s)

namespace Coupled

theorem dynamics (h : Coupled X Y S R σ) (hs : σ^2 = 1) (i : ℤ) (ht : 0 < t) :
    X.v t i = 2*σ*(drift (X.X t) i + S - ((Y.tail ht).law (X.X t i)).mean - (R+1)) ∧
      HasDerivAt (fun s => X.v s i) (pull (X.X t) i) t := by
  obtain ⟨P,Q,hf,hpq⟩ := h i
  have hm : Simple P := by
    intro s h0
    obtain ⟨hr,hb⟩ := (hpq s h0).1.invariants (X.row s h0).strict
    exact ⟨hr.1,hb⟩
  have hc : Clear Q := fun s h0 => (hpq s h0).2.ratio.2
  have hp := ((hpq t ht).1.invariants (X.row t ht).strict).1
  have hq := (hpq t ht).2.ratio.1
  rw [sub_sub]
  exact ⟨hf.speed hm hc ht hp hq,hf.accel hs hm hc ht hp⟩

def trajectory (h : Coupled X Y S R σ) (hs : σ^2 = 1) : Trajectory n where
  X := X.X
  v := X.v
  F t := pull (X.X t)
  row := X.row
  law _ ht := force_sum (X.tail ht)
  cont := X.cont
  zero := X.zero
  velocity := X.velocity
  accel i _ ht := (h.dynamics hs i ht).2

theorem speed (h : Coupled X Y S R 1) (ht : 0 < t) (i : ℤ) :
    X.v t i / 2 = drift (X.X t) i + (S-R) - ((Y.row t ht).tilt ht (X.X t i)).mean := by
  rw [(h.dynamics (by norm_num) i ht).1,OrderedLift.tilt,mean_shift,Int.cast_one]
  change 2*1*(_ + S - ((Y.tail ht).law (X.X t i)).mean - (R+1)) / 2 =
    _ + (S-R) - (((Y.tail ht).law (X.X t i)).mean + 1)
  ring

end Coupled

end Jets

end
end HeatKernel.FirstFoot
