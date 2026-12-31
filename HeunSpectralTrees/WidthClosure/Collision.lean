module

public import HeunSpectralTrees.WidthClosure.TerminalLine
public import HeunSpectralTrees.WidthClosure.Components
import Mathlib.Tactic.Linarith

/-! # Exclusion of collisions of at least k principal roots -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Complex

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {Γ : ℕ → Fin (k+1) → ℝ → ℂ} {b : Fin (k+1) → ℂ}

theorem line_impossible (hk : 2 ≤ k) {a : ℂ} (ha : a ≠ 0)
    (hi : Function.Injective b) (hb : ∀ i, ‖b i‖ = 1)
    (hr : ∀ i, ((b i)⁻¹ * a).im = 0) : False := by
  let z (i) := (b i)⁻¹*a
  have hz (i) : |(z i).re| = ‖a‖ := by
    have he : ((z i).re:ℂ) = z i := Complex.ext rfl (hr i).symm
    rw [← Real.norm_eq_abs,← Complex.norm_real,he]
    simp [z,hb]
  let f (i : Fin (k+1)) := decide (0 ≤ (z i).re)
  have hf : Function.Injective f := by
    intro i l h
    have hs : 0 ≤ (z i).re ↔ 0 ≤ (z l).re := by
      simpa [f] using congrArg (fun v : Bool => v = true) h
    apply hi
    apply inv_injective
    apply mul_right_cancel₀ ha
    apply Complex.ext _ ((hr i).trans (hr l).symm)
    change (z i).re = (z l).re
    have he := (hz i).trans (hz l).symm
    by_cases h₁ : 0 ≤ (z i).re
    · rwa [abs_of_nonneg h₁,abs_of_nonneg (hs.mp h₁)] at he
    · rw [abs_of_neg (not_le.mp h₁),abs_of_neg (not_le.mp (mt hs.mpr h₁))] at he
      exact neg_injective he
  have hh := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fin,Fintype.card_bool] at hh
  omega

theorem no_large_collision (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hr : ∀ n i, RayAt (X n,(0:ℂ)) (Γ n i))
    (hi : ∀ n, Function.Injective (Γ n))
    (hb : ∀ i, Tendsto (fun n => terminalCoefficient (Γ n i)) atTop (𝓝 (b i)))
    (hbi : Function.Injective b) :
    ∀ z, (rootPolynomial Y).rootMultiplicity z < k := by
  intro z
  by_cases hz : z = 0
  · subst z
    by_contra! hm
    obtain ⟨j,hj⟩ := one_exception hm
    have hn : Y j ≠ 0 := by
      obtain ⟨l,hl⟩ := no_total_collapse hk hX hY
      have he : l = j := by by_contra h;exact hl (hj l h)
      rwa [← he]
    exact line_impossible hk hn hbi (fun i =>
      unit_limit hk hX (fun n => hr n i) (hb i))
      (fun i => terminal_real hk hX hY hj hn (fun n => hr n i) (hb i))
  exact noncentral hk hX hY hr hi hz

end HeunSpectralTrees.WidthClosure
