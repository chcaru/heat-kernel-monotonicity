/-
Local series at the contracted center, with the exact interior and potential corrections.
-/
import PolarHeat.WallPolynomial
import PolarHeat.ContractedProfile
import PolarHeat.LocalizedCone
import PolarHeat.FaceDefect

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

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

def lead (ε : ℝ) (p : ℝ × V) :=
  wallPoly R q (site q d ε p) * m.a.h (site q d ε p)

def travel (ε : ℝ) (p : ℝ × V) :=
  ε * m.a.one d (p.1,site q d ε p)

def weightAt (ε t : ℝ) (p : ℝ × V) :=
  let x := site q d ε p
  weight R q (walls R q) x * m.a.h x * m.χ x * m.a.B d (ε*t) p.1 x

def localPart (ε t : ℝ) (p : ℝ × V) := m.weightAt ε t p * profile R G q d (1-ε) t p

def principal (j : InteriorAt R ((1-ε) • q) G) (p : ℝ × V) :=
  m.lead ε p * j.F 0 (spot q d (1-ε) p)

def linear (j : InteriorAt R ((1-ε) • q) G) (p : ℝ × V) :=
  m.lead ε p * ((1-ε) * j.poly.linear (spot q d (1-ε) p)) +
    m.lead ε p * m.travel ε p * j.F 0 (spot q d (1-ε) p)

lemma travel_smooth (ε : ℝ) : ContDiff ℝ ∞ (m.travel ε) :=
  contDiff_const.mul ((m.a.transport m.flow.central m.flow.weyl m.line).1.smooth.comp
    (contDiff_fst.prodMk (site_smooth ..)))

lemma lead_smooth (ε : ℝ) : ContDiff ℝ ∞ (m.lead ε) :=
  ((wallPoly_smooth R q).comp (site_smooth ..)).mul (m.a.reg.comp (site_smooth ..))

lemma weight_series (he : 0 < ε) (hk : m.χ =ᶠ[𝓝 ((-ε) • q)] fun _ => 1) :
    Series (m.weightAt ε) (m.lead ε) (fun p => m.lead ε p * m.travel ε p) := by
  have h := m.lead_smooth ε
  have hf := (m.a.transport m.flow.central m.flow.weyl m.line).2.1.smooth
  let J := fun p : ℝ × V => m.lead ε p * ε^2 * m.a.two d (p.1,site q d ε p)
  have hj : ContDiff ℝ ∞ J :=
    (h.mul contDiff_const).mul (hf.comp (contDiff_fst.prodMk (site_smooth ..)))
  refine (Series.poly h (h.mul (m.travel_smooth ε)) hj).congr ?_
  filter_upwards [tendsto_snd.eventually
    ((site_limit q d ε).eventually ((wallPoly_eq R q he).and hk))] with p hp
  unfold weightAt J lead travel Gauge.B
  dsimp only
  rw [hp.1,hp.2]
  ring

theorem local_series (he : 0 < ε) (hl : ε < 1)
    (hk : m.χ =ᶠ[𝓝 ((-ε) • q)] fun _ => 1) :
    Series (m.localPart ε) (m.principal j) (m.linear j) :=
  (m.weight_series he hk).mul (interior_series j (sub_pos.mpr hl) d)

lemma linear_eq :
    m.linear j =ᶠ[𝓝 0] fun p => m.principal j p *
      ((1-ε) * Riemann.correction R G (spot q d (1-ε) p) + m.travel ε p) := by
  filter_upwards [(spot_limit q d (1-ε)).eventually (j.base.and j.linear_germ)] with p hp
  dsimp only [linear,principal,Riemann.correction]
  rw [hp.1,hp.2]
  have hh : 0 < amp R (spot q d (1-ε) p) := exp_pos _
  field_simp
end LocalData
end
end PolarHeat.Stratum
