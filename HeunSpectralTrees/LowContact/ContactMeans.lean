module
public import HeunSpectralTrees.LowContact.Triple
public import HeunSpectralTrees.LowContact.Width
import Mathlib.Tactic.Linarith

/-! # The first-contact estimates from the two positive averages -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory Filter

variable {X Y Z : ℂ} {x y u : ℝ}

theorem opposite_band (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ l d, d < 1 ∧ ∀ p, Phase p 0 → l ≤ pair X Z p ∧ pair X Z p ≤ l+d := by
  let S (a : ℝ) := ∃ p, Phase p 0 ∧ a = pair X Z p
  have hn : ∃ t, S t := ⟨_,_,phase_turn 0,rfl⟩
  have hs : ∀ r, S r → ∀ t, S t → r-t ≤ max (1-x) (1-u) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact pair_diff hx hz hx₀ hx₁ hu₀ hu₁ hq hp
  obtain ⟨l,hl⟩ := range_interval hn hs
  exact ⟨l,_,max_lt (by linarith) (by linarith),fun p hp => hl _ ⟨p,hp,rfl⟩⟩

theorem entry_band (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ l d, d < 2 ∧ ∀ p, Phase p 0 → l ≤ entryValue X Y Z p ∧ entryValue X Y Z p ≤ l+d := by
  obtain ⟨l,d,hd,h⟩ := opposite_band hx hz hx₀ hx₁ hu₀ hu₁
  obtain ⟨b,_⟩ := radial_band hy.1 (phase_turn 0).1
  refine ⟨l+b.l,d+1,by linarith,?_⟩
  intro p hp
  have hm := b.holds ‖p‖ (norm_pos_iff.mpr hp.1)
  rw [← hp.2] at hm
  unfold entryValue
  exact ⟨add_le_add (h _ hp).1 hm.1,by linarith [b.width,(h _ hp).2,hm.2]⟩

variable {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
variable {μ : Measure ι} {ν : Measure κ} [NeZero μ] [NeZero ν]
variable {f : ι → ℂ} {g : κ → ℂ} {φ : ι → ℝ} {ψ : κ → ℝ} {a b : ℝ}

theorem no_first_three (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hf : Integrable f μ) (hg : Integrable g ν) {c d : ℝ}
    (hc : |c| ≤ 1) (hd : |d| = 2)
    (hφ : ∀ᵐ i ∂μ, Phase (f i) (φ i/3) ∧ Cut 0 0 a (pair X Z) (φ i))
    (hψ : ∀ᵐ j ∂ν, Phase (g j) (ψ j/3) ∧ Cut 0 a b (fun q => pair X Z q+c) (ψ j))
    (hr : Phase (((∫ i, f i ∂μ)+(∫ j, g j ∂ν))/(∫ i, f i ∂μ)) (d/3)) : False := by
  obtain ⟨l,w,hw,hl⟩ := opposite_band hx hz hx₀ hx₁ hu₀ hu₁
  rw [abs_le] at hc
  obtain ⟨r,t,h,he,hg'⟩ := integral_jump (l := l-1) (u := l+w+1)
    (by norm_num) hf hg hφ hψ (by
      rintro _ ⟨p,hp,_,_,rfl⟩
      constructor <;> linarith [hl p hp]) (by
      rintro _ ⟨p,hp,_,_,rfl⟩
      constructor <;> linarith [hl p hp]) (by linarith)
  rw [← he,← hg'] at hr
  have heq := h.difference (by norm_num) (by linarith [neg_le_abs d])
    (by linarith [le_abs_self d]) hr
  exact no_order_three hx hz hx₀ hx₁ hu₀ hu₁ (abs_le.mpr hc) (by rw [heq,hd]) h

theorem first_four (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hxy : x ≤ y) (hy₂ : y < 2) (hf : Integrable f μ) (hg : Integrable g ν)
    (hφ : ∀ᵐ i ∂μ, Phase (f i) (φ i/4) ∧ Cut 0 0 a (entryValue X Y Z) (φ i))
    (hψ : ∀ᵐ j ∂ν, Phase (g j) (ψ j/4) ∧ Cut 0 a b (fun q => entryValue X Y Z q+1) (ψ j))
    (hr : Phase (((∫ i, f i ∂μ)+(∫ j, g j ∂ν))/(∫ i, f i ∂μ)) (2/4)) :
    y < 1 ∧ x+y < 1 := by
  obtain ⟨l,w,hw,hl⟩ := entry_band hx hy hz hx₀ hx₁ hu₀ hu₁
  obtain ⟨r,t,h,he,hg'⟩ := integral_jump (l := l) (u := l+w+1)
    (by norm_num) hf hg hφ hψ (by
      rintro _ ⟨p,hp,_,_,rfl⟩
      constructor <;> linarith [hl p hp]) (by
      rintro _ ⟨p,hp,_,_,rfl⟩
      constructor <;> linarith [hl p hp]) (by linarith)
  rw [← he,← hg'] at hr
  have heq := h.difference (d := 2) (by norm_num) (by norm_num) (by norm_num) hr
  have hh : t=r+2 := by linarith
  rw [hh] at h
  exact entry hx hy hz hx₀ hx₁ hu₀ hu₁ hxy hy₂ h

end HeunSpectralTrees.LowContact
