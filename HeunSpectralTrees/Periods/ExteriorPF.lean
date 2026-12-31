module

public import HeunSpectralTrees.Periods.Primitive
public import HeunSpectralTrees.Periods.Deform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The inhomogeneous equation of the actual exterior moment series

Make the radial detour at one parameter and keep the projected contour
fixed throughout a neighbourhood. The two radial primitives identify
the transported integral on that whole neighbourhood.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t s v : ℂ} {F : ℂ → ℂ}

theorem eventually_cobounded_neighborhood {p : ℂ → Prop}
    (h : ∀ᶠ t in cobounded ℂ, p t) :
    ∀ᶠ t in cobounded ℂ, ∀ᶠ s in 𝓝 t, p s := by
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp h
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with t ht
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds ht)] with s hs
  exact hR (show s ∈ {z : ℂ | R ≤ ‖z‖} from le_of_lt hs)

theorem pf_congr (k : ℕ) (Q : ℂ[X]) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 t] g) :
    pfOperator k Q f t = pfOperator k Q g t := by
  apply Finset.sum_congr rfl
  intro j _
  rw [h.iteratedDeriv_eq (k-j)]

theorem detour_normalization (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v^2 ≠ 1)
    (hb' : (v^2)^k = 1) (ht : t ≠ 0) (hs : s ≠ 0)
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, rootRegion k Q (detourW k v t x))
    (hd : DifferentiableOn ℂ (radialDensity k Q s) (ball 0 2))
    (hF : ∀ u : ℂ, ‖u‖ < 2 → HasDerivAt F (radialDensity k Q s u) u)
    {R : ℝ} (hpos : 0 < R)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t (detourZ k v t) x‖ ≤ R)
    (hu : s ∈ ball t (1/(2*R)))
    (hi : Integrable (pathDensity t (detourZ k v t) (detourY k Q v t)) pathMeasure)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, detourZ k v t x - t ≠ 0)
    (hU : ContinuousOn (invGap t (detourZ k v t)) (Ioo 0 1)) :
    transportedPeriod k (v^2) t (detourZ k v t) (detourY k Q v t) s =
    ∫ x in (0 : ℝ)..1, radialDensity k Q s x := by
  have hh : ∀ x ∈ Ioo (0 : ℝ) 1, ‖1 - chordShift k v t s x‖ ≤ 1/2 := by
    intro x hx
    rw [chordShift_eq hk hv hb ht hx, shiftFactor, sub_sub_cancel, norm_mul]
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 2*R)] at hu
    exact (mul_le_mul_of_nonneg_left (hr x hx) (norm_nonneg _)).trans (by linarith)
  have hi' := shifted_integrable k hpos hU hr hn hi hu
  have h := detour_integral hk hv hb hb' ht hs hR hh hF hi'
  rw [primitive_difference hb' (by rw [norm_pow, hv, one_pow]) hd hF] at h
  rw [transported_value hpos hr hn hu, div_mul_eq_mul_div, h,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hb.symm)]

theorem pf_of_radial (A : Operator k) (hk : 2 ≤ k) (f : ℂ → ℂ)
    (hh : ∀ᶠ t in cobounded ℂ, HasSum (fun m : ℕ => A.moment m / t ^ (m+1)) (f t)) :
    ∀ᶠ t in cobounded ℂ, pfOperator k (A.Q k) f t = -1 / ((k : ℂ)-1) := by
  obtain ⟨v,hv,hb,hb'⟩ := chord_choice hk
  have ha := radialDensity_exact A.pos A.monic
  filter_upwards [eventually_cobounded_neighborhood
    (((hh.and (exterior_radial_formula A A.pos)).and ha).and (eventually_ne_cobounded 0)),
    detour_region k A.monic hv hb] with t hhood hR
  have hbase := hhood.self_of_nhds
  have ht := hbase.2
  have hd := hbase.1.2.1
  let z := detourZ k v t
  have hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0 := by
    intro x hx
    dsimp only [z]
    rw [ detour_gap hk hv hb ht hx]
    exact div_ne_zero (pow_ne_zero _ (chord_ne_zero hv hb hx)) (detourW_ne hk hv hb ht hx)
  obtain ⟨h₀,hb₀⟩ := detour_limits hk hv hb ht A.monic (𝓝[>] 0)
    (Ioo_mem_nhdsGT zero_lt_one) (a := 0) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by simpa only [Complex.ofReal_zero, chord_zero] using hb')
  obtain ⟨h₁,hb₁⟩ := detour_limits hk hv hb ht A.monic (𝓝[<] 1)
    (Ioo_mem_nhdsLT zero_lt_one) (a := 1) (tendsto_id.mono_left nhdsWithin_le_nhds) (by simp)
  rw [Complex.ofReal_zero, chord_zero] at hb₀
  rw [Complex.ofReal_one, chord_one] at hb₁
  have hz : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ z x :=
    fun _ hx => detourZ_diff hk hv hb ht hx
  have hU : ContinuousOn (invGap t z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).continuousWithinAt
  obtain ⟨R,hpos,hr⟩ := gap_bound hU h₀ h₁
  have hi := detour_integrable hk hv hb ht hR hd
  have he := (pf_two_ended hk A.degree_top.le hb' hb hz (detourY_continuous hk ht hR) hn
    (fun x hx => detour_cover hk A.degree_top hv hb ht hx (hR _ (mem_Icc_of_Ioo hx)))
    h₀ h₁ hb₀ hb₁ hi).2
  refine Eq.trans (pf_congr k (A.Q k) ?_) he
  filter_upwards [hhood, ball_mem_nhds t (by positivity : 0 < 1/(2*R))] with s hsh hu
  rcases hsh with ⟨⟨⟨hf,hg⟩,hd',F,hF⟩,hs⟩
  exact (hf.unique hg).trans
    (detour_normalization hk hv hb hb' ht hs hR hd' hF hpos hr hu hi hn hU).symm

end HeunSpectralTrees.Periods
