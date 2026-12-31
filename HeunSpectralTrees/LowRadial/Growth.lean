module
public import HeunSpectralTrees.LowRadial.Compact
import Mathlib.Tactic.Linarith

/-! # Control of the two unbounded ends by a harmonic polynomial -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Metric InnerProductSpace

variable {a b : ℝ} {f : ℂ → ℝ}

theorem add_above {p : ℂ} (h : above a b f p) {B : ℂ → ℝ}
    (hn : ∀ z ∈ strip a b, 0 ≤ B z) {ε : ℝ} (hε : 0 < ε) :
    above a b (fun z => f z+ε*B z) p := by
  obtain ⟨c,hc,hc'⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hc',self_mem_nhdsWithin] with z hz hz'
  exact hz.trans (le_add_of_nonneg_right (mul_nonneg hε.le (hn z hz')))

theorem erase_perturbation {x y : ℝ} (h : ∀ ε > (0:ℝ), 0 ≤ x+ε*y) : 0 ≤ x := by
  have ht : Tendsto (fun ε : ℝ => x+ε*y) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const y).const_add x
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε

def growth (a b : ℝ) (z : ℂ) := (z^2).re + (2*(a^2+b^2)+1)

theorem growth_bound (z : ℂ) (hz : z ∈ strip a b) : ‖z‖ ≤ growth a b z := by
  have hi : z.im^2 ≤ a^2+b^2 := by
    rcases le_total 0 z.im with h|h
    · nlinarith [hz.2,sq_nonneg a]
    · nlinarith [hz.1,sq_nonneg b]
  unfold growth
  rw [pow_two z,mul_re]
  linarith only [sq_norm_sub_sq_re z,hi,sq_nonneg (‖z‖-1),sq_nonneg ‖z‖]

theorem no_exceptions (hf : HarmonicOnNhd f (strip a b))
    (hb : ∀ p, edge a b p → above a b f p)
    (hm : ∃ M : ℝ, ∀ z ∈ strip a b, M ≤ f z) :
    ∀ z ∈ strip a b, 0 ≤ f z := by
  obtain ⟨M,hM⟩ := hm
  intro z hz
  apply erase_perturbation (y := growth a b z)
  intro ε hε
  have hg : HarmonicOnNhd (growth a b) (strip a b) := by
    intro y _
    have ha : AnalyticAt ℂ (fun x : ℂ => x^2) y := by fun_prop
    exact (ha.harmonicAt.comp_CLM reCLM).add (harmonicAt_const _)
  have hn (y : ℂ) (hy : y ∈ strip a b) : 0 ≤ growth a b y :=
    (norm_nonneg _).trans (growth_bound y hy)
  refine strip_min (f := fun y => f y+ε*growth a b y)
    (fun y hy => HarmonicAt.add (hf y hy) (HarmonicAt.const_smul (c := ε) (hg y hy)))
    (fun p hp => add_above (hb p hp) hn hε) ⟨(1-M)/ε,?_⟩ z hz
  intro y hy hy'
  have he := (div_le_iff₀ hε).mp (hy'.trans (growth_bound y hy))
  linarith only [he,hM y hy]

end HeunSpectralTrees.LowRadial
