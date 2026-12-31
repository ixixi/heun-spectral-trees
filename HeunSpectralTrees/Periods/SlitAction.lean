module

public import HeunSpectralTrees.Periods.SlitEnd
public import HeunSpectralTrees.Periods.SlitBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiation of each regularized action at a nonroot of the segment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t c t₀ : ℂ} {M : Multiset ℂ}

def slitLog (s₀ s : ℂ) := log s₀ + log (s/s₀)

def slitFinite (k : ℕ) (M : Multiset ℂ) (s : ℂ) :=
  ∫ x, slitRegular k M s x ∂pathMeasure

def sideAction (A : Operator k) (c t₀ t : ℂ) :=
  slitFinite k ((A.translate c).Q k).roots (t-c) - slitLog (t₀-c) (t-c)

theorem slitLog_exp {s₀ s : ℂ} (h₀ : s₀ ≠ 0) (h : s ≠ 0) :
    exp (slitLog s₀ s) = s := by
  rw [slitLog,exp_add,exp_log h₀,exp_log (div_ne_zero h h₀),mul_div_cancel₀ _ h₀]

theorem slitLog_derivative {s₀ s : ℂ} (h₀ : s₀ ≠ 0) (h : s/s₀ ∈ slitPlane) :
    HasDerivAt (slitLog s₀) (1/s) s := by
  apply ((((hasDerivAt_id' s).div_const s₀).clog h).const_add (log s₀)).congr_deriv
  rw [div_div_div_cancel_right₀ h₀]

theorem slitFinite_derivative (hk : 0 < k) (h : slitChart M t) :
    HasDerivAt (slitFinite k M) (1/t - slitPeriod k M t) t := by
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (slitChart_eventually h)
  have hd := action_diff_integral (F := slitRegular k M) (G := slitChange k M)
    (fun p hp => (slit_continuity k (hu hp.1) hp.2).1.continuousWithinAt)
    (fun p hp => (slit_continuity k (hu hp.1) hp.2).2.continuousWithinAt)
    (fun _ hs _ hx => slitRegular_derivative k (hu hs) hx) (mem_ball_self hr)
  exact hd.congr_deriv (eq_sub_of_add_eq' (slitBoundary hk h))

theorem sideAction_derivative (A : Operator k)
    (h : slitChart ((A.translate c).Q k).roots (t₀-c)) :
    ∀ᶠ t in 𝓝 t₀, HasDerivAt (sideAction A c t₀) (-sidePeriod A c t) t := by
  have hh : t₀-c ≠ 0 := h.1
  have he : Tendsto (fun z => z-c) (𝓝 t₀) (𝓝 (t₀-c)) := (continuousAt_id.sub continuousAt_const).tendsto
  have hu : (t₀-c)/(t₀-c) ∈ slitPlane := by rw [div_self hh]; exact one_mem_slitPlane
  filter_upwards [he.eventually (slitChart_eventually h),
    (he.div_const (t₀-c)).eventually (isOpen_slitPlane.eventually_mem hu)] with s hs hs'
  have hd := (slitFinite_derivative A.pos hs).sub (slitLog_derivative hh hs')
  apply (hd.comp s ((hasDerivAt_id' s).sub_const c)).congr_deriv
  simp [sidePeriod]

end HeunSpectralTrees.Periods
