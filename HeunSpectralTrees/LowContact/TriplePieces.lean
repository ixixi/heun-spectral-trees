module
public import HeunSpectralTrees.LowContact.Actual
import Mathlib.Tactic.Linarith

/-! # The three intervals of a triple contact -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Set MeasureTheory Real

variable {k A B C x u : ℝ} {F : ℝ → ℂ} {f : ℂ → ℝ} {X Z : ℂ}

def weightFactor (k : ℝ) (F : ℝ → ℂ) (g : ℝ → ℝ) (r : ℝ) :=
  (↑((g r)^(-(k⁻¹))):ℂ)*F r

theorem OnRay.weight {g : ℝ → ℝ} (h : OnRay k B F f)
    (hg : ContinuousOn g (Icc 0 B)) (hp : ∀ r ∈ Icc 0 B, 0 < g r) :
    OnRay k B (weightFactor k F g) f := by
  refine ⟨(Complex.continuous_ofReal.comp_continuousOn
    (hg.rpow_const (p := -(k⁻¹)) (fun r hr => .inl (hp r hr).ne'))).mul h.cont,?_⟩
  intro r hr hr'
  exact (h.phase r hr hr').scale (rpow_pos_of_pos (hp r ⟨hr.le,hr'⟩) _)

/-- The factor at the last radius, on each of the first two intervals. -/
def below (C : ℝ) (X Z : ℂ) := weightFactor 4 (two 4 X Z) (fun r => 1-r/C)

/-- The factor at the first radius, on the last interval. Its extension
below B is constant and only used to state continuity on a closed interval. -/
def above (A B : ℝ) (X Z : ℂ) :=
  weightFactor 4 (two 4 X Z) (fun r => max B r/A-1)

theorem below_onRay (hb : 0 < B) (hc : B < C)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    OnRay 4 B (below C X Z) (pair X Z) := by
  apply (onRay_pair hx hz hx₀ hx₁ hu₀ hu₁).weight (by fun_prop)
  intro r hr
  exact sub_pos.mpr ((div_lt_one (hb.trans hc)).mpr (hr.2.trans_lt hc))

theorem above_onRay (ha : 0 < A) (hb : A < B)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    OnRay 4 C (above A B X Z) (pair X Z) := by
  apply (onRay_pair hx hz hx₀ hx₁ hu₀ hu₁).weight (by fun_prop)
  intro r _
  exact sub_pos.mpr ((one_lt_div ha).mpr (hb.trans_le (le_max_left _ _)))

def arm₁ (A B C : ℝ) (X Z : ℂ) := prefixW 4 A B (below C X Z)
def arm₂ (A B C c : ℝ) (X Z : ℂ) :=
  arm₁ A B C X Z + tailW 4 A B c (below C X Z)
def arm₃ (A B C c d : ℝ) (X Z : ℂ) :=
  arm₂ A B C c X Z + tailW 4 B C d (above A B X Z)

theorem triple_projection (ha : 0 < A) (hb : A < B) (hc : B < C)
    (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    {a b c : ℝ} (h₁ : |a| ≤ 1) (h₂ : |b| ≤ 1) (h₃ : |c| ≤ 2) :
    ∃ T : ℂ, 0 < (arm₁ A B C X Z*T).re ∧ 0 < (arm₂ A B C a X Z*T).re ∧
      0 < (arm₃ A B C b c X Z*T).re := by
  have h' := below_onRay (ha.trans hb) hc hx hz hx₀ hx₁ hu₀ hu₁
  have h'' := above_onRay (C := C) ha hb hx hz hx₀ hx₁ hu₀ hu₁
  obtain ⟨l,d,hd,hl⟩ := triple_interval hx hz hx₀ hx₁ hu₀ hu₁ h₃
  let T := turn (-((l/4+(l+d)/4)/2))
  have hw : l+d-l < 4 := by linarith
  have hr : 0 < (arm₁ A B C X Z*T).re := by
    apply positive_projection (by norm_num : (0:ℝ) < 4) (opening_integrable (by norm_num) ha hb h')
      (φ := fun t => pair X Z (↑(A*t):ℂ)) _ hl hw
    filter_upwards [opening_phase ha hb h'] with t ht
    obtain ⟨hp,p,he,_,_,hh⟩ := ht
    exact ⟨hp,p,0,he,.inl (by norm_num),by rw [add_zero]; exact hh⟩
  have hs : ∀ {a b e : ℝ} {F : ℝ → ℂ}, 0 < a → a < b → OnRay 4 b F (pair X Z) →
      (|e| ≤ 1 ∨ e=c) → 0 < (tailW 4 a b e F*T).re := by
    intro a b e F hn hm hF he
    apply positive_projection (by norm_num : (0:ℝ) < 4)
      (second_integrable (c := e) (by norm_num) hn hm hF)
      (φ := fun t => pair X Z (↑(a+(b-a)*t):ℂ)+e) _ hl hw
    filter_upwards [second_phase (c := e) hn hm hF] with t ht
    obtain ⟨hp,p,hi,_,_,hh⟩ := ht
    exact ⟨hp,p,e,hi,he,hh⟩
  have hs' (e : ℝ) (he : |e| ≤ 1) : 0 < (arm₂ A B C e X Z*T).re := by
    rw [arm₂,add_mul,Complex.add_re]
    exact add_pos hr (hs ha hb h' (.inl he))
  refine ⟨T,hr,hs' a h₁,?_⟩
  rw [arm₃,add_mul,Complex.add_re]
  exact add_pos (hs' b h₂) (hs (ha.trans hb) hc h'' (.inr rfl))

end HeunSpectralTrees.LowContact
