module
public import HeunSpectralTrees.LowContact.ContactMeans
public import HeunSpectralTrees.LowContact.Pieces
import Mathlib.Tactic.Linarith

/-! # First-contact tests for the explicit integrals -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

variable {A B x y u : ℝ} {X Y Z : ℂ}

def two (k : ℝ) (X Z : ℂ) (r : ℝ) := kernel k X r * kernel k Z r
def three (k : ℝ) (X Y Z : ℂ) (r : ℝ) := two k X Z r * kernel k Y r

theorem onRay_pair {k : ℝ} (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    OnRay k B (two k X Z) (pair X Z) :=
  (onRay_kernel hx.plus_two (by linarith) (by linarith)).mul
    (onRay_kernel hz hu₀ (by linarith))

theorem onRay_three {k : ℝ} (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hxy : x ≤ y) (hy₂ : y < 2) : OnRay k B (three k X Y Z) (entryValue X Y Z) :=
  (onRay_pair hx hz hx₀ hx₁ hu₀ hu₁).mul (onRay_kernel hy.plus_two (by linarith) (by linarith))

def ratio (k A B c : ℝ) (F : ℝ → ℂ) :=
  (prefixW k A B F + tailW k A B c F) / prefixW k A B F

theorem no_contact_three (hA : 0 < A) (hB : A < B)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| = 2)
    (hr : Phase (ratio 3 A B c (two 3 X Z)) (d/3)) : False := by
  have h := onRay_pair (B := B) (k := 3) hx hz hx₀ hx₁ hu₀ hu₁
  exact no_first_three hx hz hx₀ hx₁ hu₀ hu₁
    (opening_integrable (by norm_num) hA hB h) (second_integrable (by norm_num) hA hB h)
    hc hd (opening_phase hA hB h) (second_phase hA hB h) hr

theorem entry_four (hA : 0 < A) (hB : A < B)
    (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hxy : x ≤ y) (hy₂ : y < 2)
    (hr : Phase (ratio 4 A B 1 (three 4 X Y Z)) (2/4)) :
    y < 1 ∧ x+y < 1 := by
  have h := onRay_three (B := B) (k := 4) hx hy hz hx₀ hx₁ hu₀ hu₁ hxy hy₂
  exact first_four hx hy hz hx₀ hx₁ hu₀ hu₁ hxy hy₂
    (opening_integrable (by norm_num) hA hB h) (second_integrable (by norm_num) hA hB h)
    (opening_phase hA hB h) (second_phase hA hB h) hr

end HeunSpectralTrees.LowContact
