module

public import HeunSpectralTrees.Periods.OmegaArc
public import HeunSpectralTrees.Periods.TipBridgePeriod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # An integral cycle for two periods at once -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v b a d : ℂ} {F J G H C D : ℂ → ℂ} {R r : ℝ}

def PairedPeriod (k : ℕ) (Q : ℂ[X]) (t : ℂ) (A p : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (z y : Fin m → ℝ → ℂ) (n : Fin m → ℤ),
    (∀ i, OrdinaryArc k Q t (z i) (y i)) ∧
    (∀ f : ℂ → ℂ → ℂ, ∑ i, (n i : ℂ)*(f (z i 1) (y i 1) - f (z i 0) (y i 0)) = 0) ∧
    ∀ᶠ s in 𝓝 t, A s = ∑ i, (n i : ℂ)*actionGerm k t (z i) (y i) s ∧
      p s = ∑ i, (n i : ℂ)*etaGerm k t (z i) (y i) s

theorem paired_four {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℂ} {A B L : ℂ → ℂ} {u v c e : ℂ}
    (hk : 2 ≤ k)
    (h₁ : MarkedArc k Q t x₁ y₁ x₂ y₂ A u)
    (h₂ : MarkedArc k Q t x₂ y₂ x₃ y₃ B v)
    (h₃ : MarkedArc k Q t x₄ y₄ x₃ y₃ C c)
    (h₄ : MarkedArc k Q t x₄ y₄ x₁ y₁ D e)
    (h₀ : L t = u+v-c+e)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt L (-(A s+B s-C s+D s)) s) :
    PairedPeriod k Q t L (fun s => (k:ℂ)*(A s+B s-C s+D s)) := by
  obtain ⟨p,P,hp,p₀,P₀,p₁,P₁,a,ha⟩ := h₁
  obtain ⟨q,U,hq,q₀,U₀,q₁,U₁,g,hg⟩ := h₂
  obtain ⟨r,V,hr,r₀,V₀,r₁,V₁,f,hf⟩ := h₃
  obtain ⟨w,W,hw,w₀,W₀,w₁,W₁,d,hdw⟩ := h₄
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
  let L' := fun s => actionGerm k t p P s + actionGerm k t q U s -
    actionGerm k t r V s + actionGerm k t w W s
  have he : L =ᶠ[𝓝 t] L' := by
    apply primitive_congr (C := fun s => -(A s+B s-C s+D s))
    · simp only [L',ha,hg,hf,hdw,h₀]
    filter_upwards [hd,hp.variation hk a,hq.variation hk g,hr.variation hk f,hw.variation hk d]
      with s hs h₁ h₂ h₃ h₄
    exact ⟨hs,((((h₁.add h₂).sub h₃).add h₄)).congr_deriv (by ring)⟩
  filter_upwards [a,g,f,d,he] with s h₁ h₂ h₃ h₄ h₅
  constructor
  · rw [Fin.sum_univ_four,h₅]
    simp [L',sub_eq_add_neg]
  rw [Fin.sum_univ_four,← h₁,← h₂,← h₃,← h₄]
  simp
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)
  field_simp
  ring

theorem PairedPeriod.of_eq {p q A : ℂ → ℂ} (hp : PairedPeriod k Q t A p)
    (he : p =ᶠ[𝓝 t] q) : PairedPeriod k Q t A q := by
  obtain ⟨m,z,y,n,ha,hb,h⟩ := hp
  refine ⟨m,z,y,n,ha,hb,?_⟩
  filter_upwards [h,he] with s hs he'
  exact ⟨hs.1,he'.symm.trans hs.2⟩

theorem PairedPeriod.integral {p A : ℂ → ℂ} (hp : PairedPeriod k Q t A p) :
    IntegralPeriod k Q t p := by
  obtain ⟨m,z,y,n,ha,hb,h⟩ := hp
  exact ⟨m,z,y,n,ha,hb,h.mono fun _ hs => hs.2⟩

end HeunSpectralTrees.Periods
