module

public import HeunSpectralTrees.LowRadial.PathContacts
public import HeunSpectralTrees.LowContact.Transport

@[expose] public section

/-! # Contact times from a continuous lifted family of straight axes -/

namespace HeunSpectralTrees.LowRadial
open Complex Set MeasureTheory HeunSpectralTrees.Finite.Low
open HeunSpectralTrees.LowContact.Motion
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {arms : ℝ → Fin (k+1) → Arm}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ}

theorem Arm.constant_moment (a : Arm) {q : ℂ}
    (he : ∀ s ∈ Ioo (0:ℝ) 1, a.weight s = q) : a.moment 0 = q := by
  have hi : a.moment 0 = ∫ _s in Ioo (0:ℝ) 1, q :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp [he s hs]
  simpa [Real.volume_real_Ioo] using hi

theorem lifted_contacts (hk : 2 ≤ k)
    (hc : ContinuousOn X (Icc 0 1))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (X t))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, X t j ≠ 0)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, X t 0 = 1)
    (hu : ∀ j, ‖X 0 j‖ = 1)
    (hs : LiftedStar X arms V Y)
    (r : ℝ → ℝ) (hr : ContinuousOn r (Icc 0 1)) (hp : ∀ s ∈ Ioo (0:ℝ) 1, 0 < r s)
    (ha : ∀ j, ∀ s ∈ Ioo (0:ℝ) 1, (arms 0 j).curve s = X 0 j * r s)
    (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ j, ∀ s ∈ Ioo (0:ℝ) 1,
      V t j s * Y t j s = c * phase k (2*(j.val:ℤ)) * ↑((1-t)+t*ℓ j)) :
    (∃ Z : Fin (k+1) → ℝ → ℂ, (∀ j, AnalyticOnNhd ℝ (Z j) (Icc 0 1)) ∧
      ∀ j, ∀ t ∈ Icc (0:ℝ) 1, Z j t = X t j) ∧
    {t ∈ Icc (0:ℝ) 1 | ∃ j l, j ≠ l ∧ SameDirection (X t j) (X t l)}.Finite := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := by simp
  have hb : RadialStart (X 0) (arms 0) := by
    obtain ⟨c,hc',he⟩ := hw 0 h0
    refine ⟨r,fun j => c * phase k (2*(j.val:ℤ)),hr,hp,fun j =>
      mul_ne_zero hc' (exp_ne_zero _),fun j s h => ⟨ha j s h,?_⟩⟩
    rw [hs.weight 0 h0 j s h]
    simpa using he j s h
  let p : StarPath k := ⟨X,arms,by omega,hc,hi,hn,hx,star_transport hk hc hi hn hs,hb⟩
  have he : ∀ t ∈ Icc (0:ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ j, (p.arms t j).moment 0 =
      c * phase k (2*(j.val:ℤ)) * ↑((1-t)+t*ℓ j) := by
    intro t ht
    obtain ⟨c,hc',he'⟩ := hw t ht
    exact ⟨c,hc',fun j => (arms t j).constant_moment fun s h =>
      (hs.weight t ht j s h).trans (he' j s h)⟩
  exact ⟨(p.lengths ℓ hℓ he).extension,p.contacts ℓ hℓ he hu⟩

end
end HeunSpectralTrees.LowRadial
