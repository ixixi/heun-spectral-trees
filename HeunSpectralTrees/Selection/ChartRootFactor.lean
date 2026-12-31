module

public import HeunSpectralTrees.Selection.ChartPower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The differential on the k-sheeted disk at a marked point
-/

@[expose] public noncomputable section

open Filter Topology Metric Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {c t : ℂ}

def coverOrder (k : ℕ) (Q : ℂ[X]) (t c : ℂ) : ℕ :=
  if c = t then k+1-Q.rootMultiplicity c else k-Q.rootMultiplicity c

theorem coverOrder_pos (hm : Q.rootMultiplicity c < k) : 0 < coverOrder k Q t c := by
  unfold coverOrder
  split <;> omega

theorem marked_factor (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : Q.rootMultiplicity c < k) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ v in 𝓝 (0:ℂ),
      (v ≠ 0 → Q.eval (c + v^k) ≠ 0) ∧
      ((k:ℂ)*v^(k-1))^k * (c+v^k-t) =
        Q.eval (c+v^k) * (v^(coverOrder k Q t c - 1)*g v)^k := by
  have hk₀ : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let w := fun v : ℂ ↦ c+v^k
  have hw : AnalyticAt ℂ w 0 := by unfold w; fun_prop
  have hw₀ : w 0 = c := by simp [w,zero_pow hk.ne']
  let m := Q.rootMultiplicity c
  obtain ⟨P,hP,hpn⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ c
  have hp : P.eval (w 0) ≠ 0 := by rw [hw₀]; exact fun h ↦ hpn (dvd_iff_isRoot.mpr h)
  have hap : AnalyticAt ℂ (fun v ↦ P.eval (w v)) 0 :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall P.differentiable)).comp hw
  have hf (v : ℂ) : Q.eval (c+v^k) = (v^k)^m * P.eval (c+v^k) := by
    rw [hP,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left]
  by_cases hc : c = t
  · have ha : AnalyticAt ℂ (fun v ↦ 1 / P.eval (w v)) 0 :=
      analyticAt_const.div hap hp
    obtain ⟨g,hg⟩ := local_kth_root hk ha (one_div_ne_zero hp)
    have hg₀ : g 0 ≠ 0 := fun h ↦ (one_div_ne_zero hp)
      (by rw [← hg.self_of_nhds.2,h,zero_pow hk.ne'])
    have hga := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hg.mono fun _ h ↦ h.1)
    refine ⟨fun v ↦ (k:ℂ)*g v,analyticAt_const.mul hga,mul_ne_zero hk₀ hg₀,?_⟩
    filter_upwards [hg,hap.continuousAt.eventually_ne hp] with v hv hv'
    have he : g v ^ k = 1 / P.eval (c+v^k) := hv.2
    have hp' : P.eval (c+v^k) ≠ 0 := hv'
    rw [hf]
    refine ⟨fun hv₀ ↦ mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hv₀)) hp',?_⟩
    have hvk : (v^(k-1))^k * v^k = (v^k)^k := by
      rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hk]
    have hprod : (v^k)^k = (v^k)^m * (v^(k+1-m-1))^k := by
      rw [show (v^k)^m = (v^m)^k by rw [← pow_mul,Nat.mul_comm,pow_mul],
        ← mul_pow,← pow_add,show m+(k+1-m-1)=k by unfold m; omega]
    rw [coverOrder,ite_eq_left hc,show c+v^k-t = v^k by rw [hc]; ring,
      mul_pow,mul_assoc,hvk,hprod,mul_pow (v^(k+1-Q.rootMultiplicity c-1)),mul_pow (k:ℂ),he]
    field_simp
    rfl
  · have hn : w 0 - t ≠ 0 := by rw [hw₀]; exact sub_ne_zero.mpr hc
    have ha : AnalyticAt ℂ (fun v ↦ (w v-t)/P.eval (w v)) 0 :=
      (hw.sub analyticAt_const).div hap hp
    obtain ⟨g,hg⟩ := local_kth_root hk ha (div_ne_zero hn hp)
    have hg₀ : g 0 ≠ 0 := fun h ↦ (div_ne_zero hn hp)
      (by rw [← hg.self_of_nhds.2,h,zero_pow hk.ne'])
    have hga := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hg.mono fun _ h ↦ h.1)
    refine ⟨fun v ↦ (k:ℂ)*g v,analyticAt_const.mul hga,mul_ne_zero hk₀ hg₀,?_⟩
    filter_upwards [hg,(P.continuous.continuousAt.comp hw.continuousAt).eventually_ne hp]
      with v hv hv'
    have he : g v ^ k = (c+v^k-t)/P.eval (c+v^k) := hv.2
    have hp' : P.eval (c+v^k) ≠ 0 := hv'
    rw [hf]
    refine ⟨fun hv₀ ↦ mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hv₀)) hp',?_⟩
    have hm' : m + (k-m-1) = k-1 := by unfold m; omega
    rw [coverOrder,ite_eq_right hc,mul_pow,mul_pow,mul_pow,he]
    change _ = (v^k)^m * _ * ((v^(k-m-1))^k * _)
    rw [show (v^k)^m = (v^m)^k by rw [← pow_mul, Nat.mul_comm,pow_mul],← hm',pow_add,mul_pow]
    field_simp

end HeunSpectralTrees.Selection
