module

public import HeunSpectralTrees.Main.Winding
public import HeunSpectralTrees.Geometry.UniqueDirection
import Mathlib.Tactic.Linarith

/-! # Leading roots are limits of ordinary ties -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Geometry Polynomial Set Metric Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {a : ℂ}

theorem root_in_closure (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : Q.eval a = 0) :
    a ∈ closure {z ∈ spectralTree k Q | Q.eval z ≠ 0} := by
  by_contra hn
  let m := Q.rootMultiplicity a
  have hm₀ : 0 < m := (rootMultiplicity_pos hQ.ne_zero).mpr ha
  obtain ⟨P,hP,hp⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero a
  have hpa : P.eval a ≠ 0 := fun he => hp (dvd_iff_isRoot.mpr he)
  have hA : AnalyticAt ℂ (fun z => P.eval z) a :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall P.differentiable)
  obtain ⟨g,hg⟩ := local_kth_root (Nat.succ_pos k) hA hpa
  have ht : ∀ᶠ z in 𝓝 a, z ∉ {w ∈ spectralTree k Q | Q.eval w ≠ 0} :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
      (compl_subset_compl.mpr subset_closure)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg.and ((P.continuous.continuousAt.eventually_ne hpa).and ht))
  let U := sphere a (r/2)
  have hu (z : ℂ) (hz : z ∈ U) : z ∈ ball a r := by
    exact mem_ball.mpr ((mem_sphere.mp hz).trans_lt (half_lt_self hr))
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ a := by
    intro hza
    have he := mem_sphere.mp hz
    rw [hza,dist_self] at he
    exact (half_pos hr).ne he
  have he (z : ℂ) : Q.eval z = (z-a)^m * P.eval z := by
    conv_lhs => rw [hP]
    simp only [m,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  have hq (z : ℂ) (hz : z ∈ U) : Q.eval z ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (hne z hz))) (h z (hu z hz)).2.1
  have hnt (z : ℂ) (hz : z ∈ U) : ¬ IsTie k Q z := fun htie =>
    (h z (hu z hz)).2.2 ⟨Or.inr ⟨hq z hz,htie⟩,hq z hz⟩
  obtain ⟨d,hc,hpow⟩ := unique_direction_continuousOn hk hd hQ hm
    (U:=U) (fun z hz => ⟨hq z hz,hnt z hz⟩)
  let b := fun z : ℂ => ((‖Q.eval z‖ ^ ((k+1:ℕ):ℝ)⁻¹ : ℝ) : ℂ)
  have hb : Continuous b := Complex.continuous_ofReal.comp
    (Q.continuous.norm.rpow_const (fun _ => Or.inr (by positivity)))
  have hg₀ (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    have hv := (h z (hu z hz)).1.2
    intro he'
    rw [he',zero_pow (Nat.succ_ne_zero k)] at hv
    exact (h z (hu z hz)).2.1 hv.symm
  have hgc : ContinuousOn g U := fun z hz =>
    (h z (hu z hz)).1.1.continuousAt.continuousWithinAt
  have hh : k+1 ∣ m := by
    apply divides_of_continuous_power (Nat.succ_pos k) (half_pos hr)
      ((hc.mul hb.continuousOn).div hgc hg₀)
    intro z hz
    have hb' : b z ^ (k+1) = (‖Q.eval z‖:ℂ) := by
      rw [show b z = _ from rfl,← Complex.ofReal_pow,
        Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero k)]
    change (d z * b z / g z)^(k+1) = (z-a)^m
    rw [div_pow,mul_pow,hpow _ hz,hb',div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq z hz))),
      (h z (hu z hz)).1.2,he,mul_div_cancel_right₀ _ (h z (hu z hz)).2.1]
  exact (lt_trans (hm a) (Nat.lt_succ_self k)).not_ge (Nat.le_of_dvd hm₀ hh)

end HeunSpectralTrees
