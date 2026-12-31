module

public import HeunSpectralTrees.Geometry.LevelCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lifting a point to any higher level -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {L H : ℝ}

/-- For any factor greater than one there is a short chord gaining
height with less cost than the inflated height difference. -/
theorem HasEndChart.ascent (hc : HasEndChart (density k Q t) (endHeight k Q t) z)
    (hk : 0 < k) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {c A : ℝ} (hc' : 1 < c)
    (hA : A < ‖z‖) (hH : endHeight k Q t z < H) :
    ∃ y, A < ‖y‖ ∧ endHeight k Q t y < H ∧
      distanceTo k Q t z {y} < c * (endHeight k Q t y - endHeight k Q t z) := by
  obtain ⟨v,M,r,hv,hM,hr,hρ,hstep⟩ := hc.local_ascent hc'
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    ((continuous_norm.continuousAt.eventually (lt_mem_nhds hA)).and
      (hc.continuousAt.eventually (gt_mem_nhds hH)))
  obtain ⟨s,hs,hsr⟩ := exists_between (lt_min hr hε)
  have hdist (x : ℝ) (hx : 0 ≤ x) : dist (z + (x:ℂ)*v) z = x := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hx,hv,mul_one]
  have h := hnear (z + (s:ℂ)*v)
    (mem_ball.mpr ((hdist s hs.le).trans_lt (lt_min_iff.mp hsr).2))
  refine ⟨_,h.1,h.2,?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.le).mpr
    ((density_on_line hk hQ.ne_zero hm t z v hv).integrableOn_isCompact
      isCompact_Icc)
  have hlow := distanceTo_le_chord k Q t z v hv hs.le hi
  have hup : (∫ x in (0 : ℝ)..s, density k Q t (z + (x : ℂ) * v)) ≤
      ∫ _x in (0 : ℝ)..s, M := by
    refine intervalIntegral.integral_mono_on hs.le hi intervalIntegrable_const ?_
    intro x hx
    exact hρ _ (mem_ball.mpr ((hdist x hx.1).trans_le hx.2 |>.trans_lt (lt_min_iff.mp hsr).1))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm s] at hup
  exact (hlow.trans hup).trans_lt (hstep s hs (lt_min_iff.mp hsr).1)

/-- A maximizing point in the closed accessible region would admit
a further ascent unless its height were the target height. -/
theorem IsHigh.ascent (hL : IsHigh k Q t L) (hLH : L ≤ H)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hz : z ∈ highLevel k Q t L) {c : ℝ} (hc : 1 < c) :
    ∃ w ∈ highLevel k Q t H, distanceTo k Q t z {w} ≤ c * (H-L) := by
  obtain ⟨A,hA,hreg,hlo⟩ := hL
  let D := fun x : ℂ => distanceTo k Q t z {x}
  let h := endHeight k Q t
  let B := {x : ℂ | A ≤ ‖x‖}
  let S := B ∩ {x | h x ≤ H} ∩ {x | D x ≤ c * (h x - L)}
  have hc₀ := zero_lt_one.trans hc
  have hlarge (x : ℂ) (hx : endRadius Q t ≤ ‖x‖) (hx' : L ≤ h x) : A < ‖x‖ :=
    lt_of_not_ge fun h' => (hlo _ hx h').not_ge hx'
  have hz' : h z = L := hz.2
  have hne : z ∈ S := by
    refine ⟨⟨(hlarge z hz.1 hz'.ge).le,hz'.trans_le hLH⟩,?_⟩
    simp [hz',D,distanceTo_self]
  have hD : Continuous D :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_id)
  have hh : ContinuousOn h B := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
  have hclosed : IsClosed S := by
    have hb : IsClosed B := isClosed_le continuous_const continuous_norm
    exact (hb.isClosed_le hh continuousOn_const).isClosed_le hD.continuousOn
      (continuousOn_const.mul ((hh.mono inter_subset_left).sub continuousOn_const))
  have hcompact : IsCompact S :=
    (compact_metric_ball hk hd hQ hm t z (c * (H-L))).of_isClosed_subset hclosed fun x hx =>
      hx.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub hx.1.2 le_rfl) hc₀.le)
  obtain ⟨x,hx,hmax⟩ := hcompact.exists_isMaxOn ⟨z,hne⟩ (hh.mono fun _ hy => hy.1.1)
  have hx₁ := hA.trans hx.1.1
  have hx₂ := hlarge x hx₁ (hz'.ge.trans (hmax hne))
  rcases (show h x ≤ H from hx.1.2).eq_or_lt with he|hlt
  · exact ⟨x,⟨hx₁,he⟩,by rw [← he]; exact hx.2⟩
  obtain ⟨y,hy,hy',hcost⟩ := (hreg x hx₂.le).ascent hk hQ hm hc hx₂ hlt
  have hgt : h x < h y := sub_pos.mp (pos_of_mul_pos_right
    ((distanceTo_nonneg k Q t x _).trans_lt hcost) hc₀.le)
  exfalso
  apply hgt.not_ge
  apply hmax
  refine ⟨⟨hy.le,hy'.le⟩,(distanceTo_triangle hk hd hm t z x y).trans ?_⟩
  change D x + _ ≤ _
  change distanceTo k Q t x {y} < c * (h y - h x) at hcost
  linarith [show D x ≤ c * (h x - L) from hx.2]

/-- The exact cost is attained at a single point of the target level. -/
theorem IsHigh.lift (hL : IsHigh k Q t L) (hLH : L ≤ H)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hz : z ∈ highLevel k Q t L) (hc : IsCompact (highLevel k Q t H)) :
    ∃ w ∈ highLevel k Q t H, distanceTo k Q t z {w} = H-L := by
  obtain ⟨u,hu,_⟩ := hL.ascent hLH hk hd hQ hm hz (show 1 < (2:ℝ) by norm_num)
  obtain ⟨w,hw,he⟩ := compact_nearest hk hd hm t z hc ⟨u,hu⟩
  refine ⟨w,hw,le_antisymm ?_ ?_⟩
  · have ht : Tendsto (fun c : ℝ => c * (H-L)) (𝓝[>] 1) (𝓝 (1 * (H-L))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
    rw [one_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with c hc'
    obtain ⟨y,hy,hy'⟩ := hL.ascent hLH hk hd hQ hm hz hc'
    exact he.ge.trans ((distanceTo_le_point hk hd hm t z hy).trans hy')
  · exact (le_add_of_nonneg_left (distanceTo_nonneg k Q t z _)).trans
      (hL.lower hLH hk hd hm (Or.inr hz) hw)

end HeunSpectralTrees.Geometry
