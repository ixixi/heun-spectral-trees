module
public import HeunSpectralTrees.LowContact.Width
public import HeunSpectralTrees.LowContact.Forms
public import HeunSpectralTrees.LowContact.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Normalized phase lift of a radial integral -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open MeasureTheory Filter Real

/-- Obtain an actual lift without choosing a measurable phase. -/
theorem integral_enclosed {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [NeZero μ]
    {f : ι → ℂ} {s : ℝ → Prop} {k l u : ℝ} (hk : 0 < k) (hf : Integrable f μ)
    (hp : ∀ᵐ i ∂μ, ∃ x, Phase (f i) (x/k) ∧ s x ∧ l ≤ x ∧ x ≤ u)
    (hw : u-l < k) :
    ∃ a, Phase (∫ i, f i ∂μ) (a/k) ∧ Bounds s a ∧ l ≤ a ∧ a ≤ u := by
  classical
  let h (i : ι) (x : ℝ) := Phase (f i) (x/k) ∧ s x ∧ l ≤ x ∧ x ≤ u
  let φ (i : ι) := if e : ∃ x, h i x then e.choose else 0
  have hφ : ∀ᵐ i ∂μ, h i (φ i) := hp.mono (by
    intro i he
    unfold φ
    rw [dite_eq_left (show ∃ x, h i x from he)]
    exact he.choose_spec)
  obtain ⟨a,ha,hb⟩ := integral_bounds (s := fun x => s x ∧ l ≤ x ∧ x ≤ u)
    (φ := φ) hk hf hφ (fun _ e => e.2) hw
  exact ⟨a,ha,⟨fun h' => hb.lower (fun x e => h' x e.1),
    fun h' => hb.upper (fun x e => h' x e.1)⟩,hb.lower (fun _ e => e.2.1),
    hb.upper (fun _ e => e.2.2)⟩

def liftError (k θ : ℝ) (W : ℂ) := k*((W / turn ((k+1)*θ/k)).arg / π)

theorem liftError_eq {k θ e : ℝ} {W : ℂ}
    (hk : 0 < k) (h : Phase W (((k+1)*θ+e)/k)) (h₁ : -k < e) (h₂ : e < k) :
    liftError k θ W = e ∧ W/turn ((k+1)*θ/k) ∈ Complex.slitPlane := by
  have he := h.div (phase_turn ((k+1)*θ/k))
  rw [add_div,add_sub_cancel_left] at he
  have hh := he.arg_eq ((lt_div_iff₀ hk).mpr (by linarith)) ((div_lt_one hk).mpr h₂).le
  constructor
  · rw [liftError,hh,mul_div_cancel_left₀ _ pi_pos.ne',mul_div_cancel₀ _ hk.ne']
  · apply Complex.mem_slitPlane_iff_arg.mpr
    exact ⟨ne_of_lt (by rw [hh];exact mul_lt_of_lt_one_right pi_pos ((div_lt_one hk).mpr h₂)),he.1⟩

theorem liftError_continuous {T : Type*} [TopologicalSpace T] {k : ℝ} {t : T}
    {θ : T → ℝ} {W : T → ℂ} (hθ : ContinuousAt θ t) (hw : ContinuousAt W t)
    (h : W t / turn ((k+1)*θ t/k) ∈ Complex.slitPlane) :
    ContinuousAt (fun x => liftError k (θ x) (W x)) t := by
  have hu : ContinuousAt (fun x => turn ((k+1)*θ x/k)) t := by
    unfold turn
    fun_prop
  exact continuousAt_const.mul (((Complex.continuousAt_arg h).comp (f := fun x => W x / turn ((k+1)*θ x/k))
    (hw.div hu (turn_ne _))).div_const _)

end HeunSpectralTrees.LowContact
