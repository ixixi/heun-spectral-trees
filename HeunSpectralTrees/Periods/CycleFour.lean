module

public import HeunSpectralTrees.Periods.EndBridgePeriod
public import HeunSpectralTrees.Periods.TipBridgePeriod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The integer cycle obtained by cutting out the tip and the normalized end -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v b a d : ℂ} {F J G H C D : ℂ → ℂ} {R r : ℝ}

def ScaledArc (k : ℕ) (Q : ℂ[X]) (t w y v b : ℂ) (C : ℂ → ℂ) : Prop :=
  ∃ z Y : ℝ → ℂ, OrdinaryArc k Q t z Y ∧ z 0 = w ∧ Y 0 = y ∧ z 1 = v ∧ Y 1 = b ∧
    ∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹ * etaGerm k t z Y s = C s

theorem initial_scaled_arc (hk : 2 ≤ k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G) (hb : TipCut k t v b D R F H) :
    ScaledArc k Q t w y v b (D-C) := by
  have hk' : 0 < k := by omega
  refine ⟨_,_,ordinary_initial hk' hf ha hb,?_,?_,?_,?_,initial_period hk hf ha hb⟩
  · simp [initialZ,bridge_start (ha.init_ne hk'),ha.start.1]
  · simp [initialY,initialZ,bridge_start (ha.init_ne hk'),ha.start.1,ha.start.2]
  · simp [initialZ,bridge_end (hb.init_ne hk'),hb.start.1]
  · simp [initialY,initialZ,bridge_end (hb.init_ne hk'),hb.start.1,hb.start.2]

theorem join_initial (hk : 2 ≤ k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G)
    (hj : TipPatch k Q t r J) (hb : TipCut k t v b D r J H) :
    ScaledArc k Q t w y v b (D-C) := by
  rcases le_total r R with h|h
  · obtain ⟨_,hb'⟩ := hb.extend hf hj (by omega) h
    exact initial_scaled_arc hk hf ha hb'
  obtain ⟨_,ha'⟩ := ha.extend hj hf (by omega) h
  exact initial_scaled_arc hk hj ha' hb

theorem join_terminal (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (ha : a ≠ 0) (hb : d ≠ 0)
    (hr : terminalRadius k Q t r) (hw : ‖a‖ < r)
    (hR : terminalRadius k Q t R) (hv : ‖d‖ < R) :
    ScaledArc k Q t a⁻¹ (endY k Q a t 1) d⁻¹ (endY k Q d t 1)
      (fun s => endC k Q a s - endC k Q d s) := by
  have hmax : terminalRadius k Q t (max r R) := by
    rcases le_total r R with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  obtain ⟨h₁,h₂⟩ := tail_period hk hd ha hb hmax (hw.trans_le (le_max_left _ _))
    (hv.trans_le (le_max_right _ _))
  exact ⟨_,_,h₁,by simp [tailZ,bridge_start ha],by simp [tailY,bridge_start ha,endY],
    by simp [tailZ,bridge_end hb],by simp [tailY,bridge_end hb,endY],h₂⟩

theorem closed_four {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℂ} {A B : ℂ → ℂ}
    (hk : 0 < k)
    (h₁ : ScaledArc k Q t x₁ y₁ x₂ y₂ A)
    (h₂ : ScaledArc k Q t x₂ y₂ x₃ y₃ B)
    (h₃ : ScaledArc k Q t x₄ y₄ x₃ y₃ C)
    (h₄ : ScaledArc k Q t x₄ y₄ x₁ y₁ D) :
    IntegralPeriod k Q t (fun s => (k:ℂ)*(A s+B s-C s+D s)) := by
  obtain ⟨p,P,hp,p₀,P₀,p₁,P₁,a⟩ := h₁
  obtain ⟨q,U,hq,q₀,U₀,q₁,U₁,b⟩ := h₂
  obtain ⟨r,V,hr,r₀,V₀,r₁,V₁,c⟩ := h₃
  obtain ⟨w,W,hw,w₀,W₀,w₁,W₁,d⟩ := h₄
  refine ⟨4,![p,q,r,w],![P,U,V,W],![1,1,-1,1],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
    · exact hw
  · intro f
    rw [Fin.sum_univ_four]
    simp [p₀,P₀,p₁,P₁,q₀,U₀,q₁,U₁,r₀,V₀,r₁,V₁,w₀,W₀,w₁,W₁]
  filter_upwards [a,b,c,d] with s ha hb hc hd
  rw [Fin.sum_univ_four,← ha,← hb,← hc,← hd]
  simp
  have hn := Nat.cast_ne_zero (R := ℂ) |>.mpr hk.ne'
  field_simp
  ring

end HeunSpectralTrees.Periods
