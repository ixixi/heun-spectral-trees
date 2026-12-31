module

public import HeunSpectralTrees.Main.LeafHeight
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The Lipschitz estimate at a regular starting point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Interval Topology NNReal

variable {k : ℕ} {P : ℂ[X]} {u t z a : ℂ} {M r : ℝ}

def flatDensity (k : ℕ) (P : ℂ[X]) (a : ℂ) : ℝ := ‖(P.eval a)⁻¹‖ ^ (1/(k:ℝ))

theorem RegularStart.chord (hu : RegularStart k P u) (hk : 0 < k)
    (h₁ : u ∈ ball a r) (h₂ : t ∈ ball a r)
    (hb : ∀ z ∈ ball a (3*r), flatDensity k P z ≤ M) :
    distanceTo k (moving P u) u u {t} ≤ M * dist t u := by
  by_cases he : t = u
  · simp [he,distanceTo_self]
  let L := ‖t-u‖
  let v := (t-u) / (L:ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_self hL.ne']
  have hv' : u + (L : ℂ) * v = t := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  have hi := (density_on_line hk hu.monic.ne_zero hu.mult u u v hv).integrableOn_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := L))
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi
  have h := distanceTo_le_chord k (moving P u) u u v hv hL.le hi'
  rw [hv'] at h
  apply h.trans
  have hM : IntervalIntegrable (fun _ => M) volume 0 L := intervalIntegrable_const
  have h' : ∀ x ∈ Ioo 0 L, density k (moving P u) u (u + (x:ℂ)*v) ≤ M := by
    intro x hx
    have hn : dist (u + (x:ℂ)*v) u = x := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,hv,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hx.1]
    rw [cancel_density k P (dist_pos.mp (hn.symm ▸ hx.1 : 0 < dist (u + (x:ℂ)*v) u))]
    apply hb
    rw [mem_ball]
    have hLt : x < dist t u := by simpa [dist_eq_norm,L] using hx.2
    linarith [dist_triangle (u + (x:ℂ)*v) u a, dist_triangle_right t u a,
      mem_ball.mp h₁,mem_ball.mp h₂]
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hL.le hi' hM h').trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,dist_eq_norm,mul_comm]

theorem start_local_bound (hk : 0 < k) (ht : ∀ᶠ z in 𝓝 t, RegularStart k P z)
    (hM : flatDensity k P t < M) :
    ∃ r > (0:ℝ), LipschitzOnWith ⟨M,(Real.rpow_nonneg (norm_nonneg _) _).trans hM.le⟩
      (startHeight k P) (ball t r) := by
  have hd : ContinuousAt (flatDensity k P) t := by
    unfold flatDensity
    exact ((P.continuous.continuousAt.inv₀ ht.self_of_nhds.nonzero).norm.rpow_const
      (Or.inr (by positivity)))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht.and (hd.eventually (gt_mem_nhds hM)))
  refine ⟨r/3,by linarith, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hs : ball t (r/3) ⊆ ball t r := ball_subset_ball (by linarith)
  have hx' := (h (hs hx)).1
  have hy' := (h (hs hy)).1
  have hb : ∀ z ∈ ball t (3*(r/3)), flatDensity k P z ≤ M := by
    rw [show 3*(r/3)=r by ring]
    exact fun z hz => (h hz).2.le
  have h₁ := hx'.chord hk hx hy hb
  have h₂ := hy'.chord hk hy hx hb
  rw [dist_comm y x] at h₁
  rw [Real.dist_eq,abs_le]
  change - (M * dist x y) ≤ _ ∧ _ ≤ M * dist x y
  constructor <;> linarith [hx'.bound hy' hk,hy'.bound hx' hk]

theorem start_slope_bound (hk : 0 < k) (ht : ∀ᶠ z in 𝓝 t, RegularStart k P z) :
    ‖fderiv ℝ (startHeight k P) t‖ ≤ flatDensity k P t := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hM
  obtain ⟨r,hr,h⟩ := start_local_bound hk ht hM
  exact norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds t hr) h

end HeunSpectralTrees.Planar
