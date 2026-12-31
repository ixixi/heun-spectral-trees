module
public import HeunSpectralTrees.LowContact.Lifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The radial phase formula for the actual product integral -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory Filter

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {X : ι → ℂ} {Q : ℂ} {k θ : ℝ}

def errors (s : Finset ι) (X : ι → ℂ) (Q : ℂ) (t : ℝ) :=
  ∑ i ∈ s, δ (X i) (t*Q)

theorem radial_phase_full {j : ι} (hj : j ∉ s) (hj' : X j = Q)
    (hk : 0 < k) (hq : Phase Q θ)
    {t : ℝ} (_ht : 0 < t) (ht' : t < 1) (h : ∀ i ∈ s, 1-(t:ℂ)*Q/X i ≠ 0) :
    Phase (radialForm (insert j s) X (t*Q) Q k θ) (((k+1)*θ+errors s X Q t)/k) := by
  have hm : 1-(t:ℂ)*Q/X j ≠ 0 := by
    rw [hj',mul_div_cancel_right₀ _ hq.1]
    exact sub_ne_zero.mpr (by exact_mod_cast ht'.ne')
  have hs : ∀ i ∈ insert j s, 1-(t:ℂ)*Q/X i ≠ 0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|he
    · exact hm
    · exact h i he
  have hp := radial_phase _ X hk hq hs
  have hδ : δ (X j) (t*Q) = 0 := by
    rw [hj',δ,mul_div_cancel_right₀ _ hq.1,delta_on_real,ite_eq_right ht'.le.not_gt]
  rw [Finset.sum_insert hj,hδ,zero_add] at hp
  exact hp

theorem radial_lift {j : ι} (hj : j ∉ s) (hj' : X j = Q)
    (hk : 0 < k) (hk' : (s.card:ℝ) = k) (hq : Phase Q θ)
    (hx : ∀ i, X i ≠ 0) (ho : ∃ i ∈ s, (Q/X i).arg ≠ 0)
    {μ : Measure ℝ} [NeZero μ]
    (hf : Integrable (fun t : ℝ => radialForm (insert j s) X (t*Q) Q k θ) μ)
    (h : ∀ᵐ (t : ℝ) ∂μ, 0 < t ∧ t < 1 ∧ ∀ i ∈ s, 1-(t:ℂ)*Q/X i ≠ 0) :
    let W := ∫ t : ℝ, radialForm (insert j s) X (t*Q) Q k θ ∂μ
    let E := liftError k θ W
    Phase W (((k+1)*θ+E)/k) ∧ Between μ (errors s X Q) E ∧
      W / turn ((k+1)*θ/k) ∈ Complex.slitPlane := by
  obtain ⟨l,u,hl,hu,hw,ha⟩ := radial_width s hx hq.1 ho
  rw [hk'] at hw
  have hp : ∀ᵐ (t : ℝ) ∂μ, Phase (radialForm (insert j s) X (t*Q) Q k θ)
      (((k+1)*θ+errors s X Q t)/k) := by
    filter_upwards [h] with t ht using radial_phase_full hj hj' hk hq ht.1 ht.2.1 ht.2.2
  have hb : ∀ᵐ (t : ℝ) ∂μ, ((k+1)*θ+l)/k ≤ ((k+1)*θ+errors s X Q t)/k ∧
      ((k+1)*θ+errors s X Q t)/k ≤ ((k+1)*θ+u)/k := by
    filter_upwards [h] with t ht
    exact ⟨(div_le_div_iff_of_pos_right hk).mpr (add_le_add (le_refl _) (ha t ht.1).1),
      (div_le_div_iff_of_pos_right hk).mpr (add_le_add (le_refl _) (ha t ht.1).2)⟩
  obtain ⟨a,pa,ba⟩ := phase_of_integral hf hp
    (l := ((k+1)*θ+l)/k) (u := ((k+1)*θ+u)/k)
    (by rw [← sub_div,div_lt_one hk]; linarith) hb
  let e := a*k-(k+1)*θ
  have he : Between μ (errors s X Q) e := by
    constructor
    · intro b h₁
      have h₂ := ba.lower (b := ((k+1)*θ+b)/k) (h₁.mono fun _ h₃ =>
        (div_le_div_iff_of_pos_right hk).mpr (add_le_add (le_refl _) h₃))
      unfold e
      linarith [(div_le_iff₀ hk).mp h₂]
    · intro b h₁
      have h₂ := ba.upper (b := ((k+1)*θ+b)/k) (h₁.mono fun _ h₃ =>
        (div_le_div_iff_of_pos_right hk).mpr (add_le_add (le_refl _) h₃))
      unfold e
      linarith [(le_div_iff₀ hk).mp h₂]
  have h₁ : l ≤ e := he.lower (h.mono fun t ht => (ha t ht.1).1)
  have h₂ : e ≤ u := he.upper (h.mono fun t ht => (ha t ht.1).2)
  have ht : ((k+1)*θ+e)/k = a := by unfold e;field_simp;ring
  rw [← ht] at pa
  obtain ⟨heq,hs⟩ := liftError_eq hk pa (by linarith) (by linarith)
  dsimp only
  rw [heq]
  exact ⟨pa,he,hs⟩

end HeunSpectralTrees.LowContact
