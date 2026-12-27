/-
The centered subset sums commute with differentiation and terminal limits.
-/
import FirstFoot.CoolCross

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {X Y : Trajectory n} {t : ℝ} {u v : ℤ → ℝ}

theorem block_d {A B : ℝ → ℤ → ℝ} {f g : ℤ → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => A s i) (f i) t)
    (hb : ∀ i, HasDerivAt (fun s => B s i) (g i) t) (I : Finset ℕ) :
    HasDerivAt (fun s => block n (A s) (B s) I) (block n f g I) t := by
  have hh (i : ℕ) : HasDerivAt (fun s => diff (A s) (B s) i) (diff f g i) t :=
    (ha i).fun_sub (hb i)
  have hm : HasDerivAt (fun s => mean n (A s) (B s)) (mean n f g) t :=
    (HasDerivAt.fun_sum (u := range n) (A := fun i s => diff (A s) (B s) i)
      fun i _ => hh i).div_const n
  exact HasDerivAt.fun_sum (A := fun i s => dev n (A s) (B s) i) fun i _ => (hh i).fun_sub hm

theorem block_cont (X Y : Trajectory n) (I : Finset ℕ) :
    ContinuousOn (fun s => block n (X.X s) (Y.X s) I) (Set.Ici 0) := by
  have hh (i : ℕ) : ContinuousOn (fun s => diff (X.X s) (Y.X s) i) (Set.Ici 0) :=
    (X.cont i).sub (Y.cont i)
  have hm : ContinuousOn (fun s => mean n (X.X s) (Y.X s)) (Set.Ici 0) :=
    (continuousOn_finsetSum (f := fun i : ℕ => fun s => diff (X.X s) (Y.X s) i)
      (range n) (fun i _ => hh i)).div_const n
  exact continuousOn_finsetSum (f := fun i s => dev n (X.X s) (Y.X s) i)
    I fun i _ => (hh i).sub hm

theorem End.block_limit (hx : End X u) (hy : End Y v)
    {I : Finset ℕ} (hi : I ⊆ range n) :
    Tendsto (fun s => block n (X.X s) (Y.X s) I/s) atTop (𝓝 (block n u v I)) := by
  have hd (i : ℕ) (h : i ∈ range n) :
      Tendsto (fun s => diff (X.X s) (Y.X s) i/s) atTop (𝓝 (diff u v i)) := by
    simpa only [diff,sub_div] using (hx i h).sub (hy i h)
  have hm : Tendsto (fun s => mean n (X.X s) (Y.X s)/s) atTop (𝓝 (mean n u v)) := by
    have h := (tendsto_finsetSum (f := fun i : ℕ => fun s => diff (X.X s) (Y.X s) i/s)
      (range n) hd).div_const n
    simp only [mean]
    simp only [← sum_div] at h
    exact h.congr fun s => div_right_comm _ _ _
  have he (i : ℕ) (h : i ∈ I) :
      Tendsto (fun s => dev n (X.X s) (Y.X s) i/s) atTop (𝓝 (dev n u v i)) := by
    simpa only [dev,sub_div] using (hd i (hi h)).sub hm
  simpa only [block,← sum_div] using tendsto_finsetSum
    (f := fun i s => dev n (X.X s) (Y.X s) i/s) I he

end Cooling

end
end HeatKernel.FirstFoot
