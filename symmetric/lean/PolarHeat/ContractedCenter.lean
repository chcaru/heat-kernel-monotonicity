/-
Center and parameter derivative in coordinates translated to the contracted point.
-/
import PolarHeat.LocalSeries

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ}

variable {ε b r : ℝ} {G : ℝ → V → ℝ}

def spot (q d : V) (b : ℝ) (p : ℝ × V) := b • (q+p.1 • d) + p.2

def site (q d : V) (ε : ℝ) (p : ℝ × V) := spot q d (1-ε) p - q

def center (q d : V) (ε s : ℝ) := site q d ε (s,0)

lemma spot_zero (q d : V) (b : ℝ) : spot q d b 0 = b • q := by simp [spot]

lemma site_zero (q d : V) (ε : ℝ) : site q d ε 0 = (-ε) • q := by
  rw [site,spot_zero]
  module

lemma shift_center (q d : V) (ε s : ℝ) (y : V) :
    site q d ε (s,y) = center q d ε s + y := by
  simp [center,site,spot,add_sub_right_comm]

lemma center_eq (q d : V) (ε s : ℝ) :
    center q d ε s = (-ε) • q + ((1-ε)*s) • d := by
  simp only [center,site,spot,add_zero]
  module

lemma spot_smooth (q d : V) (b : ℝ) :
    ContDiff ℝ ∞ (spot q d b) := by unfold spot; fun_prop

lemma site_smooth (q d : V) (ε : ℝ) :
    ContDiff ℝ ∞ (site q d ε) := (spot_smooth q d _).sub contDiff_const

lemma spot_limit (q d : V) (b : ℝ) :
    Tendsto (spot q d b) (𝓝 0) (𝓝 (b • q)) := by
  simpa only [spot_zero] using (spot_smooth q d b).continuous.tendsto 0

lemma site_limit (q d : V) (ε : ℝ) :
    Tendsto (site q d ε) (𝓝 0) (𝓝 ((-ε) • q)) := by
  simpa only [site_zero] using (site_smooth q d ε).continuous.tendsto 0

lemma spot_start (q d : V) (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℝ × V => (b*p.1,spot q d b p.2))
      (atStart (0:ℝ × V)) (atStart (b • q)) :=
  (show Tendsto (fun p : ℝ × ℝ × V => b*p.1) (atStart (0:ℝ × V)) (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using! (show Tendsto (@Prod.fst ℝ (ℝ × V)) (atStart 0) (𝓝 0) from
        tendsto_fst.mono_right nhdsWithin_le_nhds).const_mul b,
      atStart_pos.mono fun _ hp => mul_pos hb hp⟩).prodMk ((spot_limit q d b).comp tendsto_snd)

lemma spot_slope (q d : V) (b : ℝ) (p : ℝ × V) :
    fderiv ℝ (spot q d b) p clock = b • d := by
  have hf := ((spot_smooth q d b).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
    p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have he : HasDerivAt (fun t => spot q d b (t,p.2)) (b • d) p.1 := by
    simpa [spot] using! ((((hasDerivAt_id' p.1).smul_const d).const_add q).const_smul b).add_const p.2
  exact hf.unique he
end
end PolarHeat.Stratum
