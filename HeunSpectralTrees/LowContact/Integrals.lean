module
public import HeunSpectralTrees.LowContact.Jump
public import HeunSpectralTrees.LowContact.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # From the two integrals to a phase jump -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory Filter

variable {k a b e : ℝ}

theorem phase_unique {z : ℂ} (ha : Phase z (a/k)) (hb : Phase z (b/k))
    (hk : 0 < k) (ha₁ : -k < a) (ha₂ : a < k) (hb₁ : -k < b) (hb₂ : b < k) :
    a = b := by
  have h₁ := ha.arg_eq ((lt_div_iff₀ hk).mpr (by linarith)) (div_le_one_of_le₀ ha₂.le hk.le)
  have h₂ := hb.arg_eq ((lt_div_iff₀ hk).mpr (by linarith)) (div_le_one_of_le₀ hb₂.le hk.le)
  exact (div_left_inj' hk.ne').mp (mul_left_cancel₀ pi_pos.ne' (h₁.symm.trans h₂))

theorem Jump.difference {s t : ℝ → Prop} (h : Jump k a e s t)
    {d : ℝ} (hk : 0 < k) (hd : -k < d) (hd' : d < k)
    (hr : Phase ((h.z+h.w)/h.z) (d/k)) : e-a = d := by
  have ht := h.total.div h.initial
  rw [← sub_div] at ht
  have ha := h.first.lower fun _ he => (h.hs _ he).1
  have ha' := h.first.upper fun _ he => (h.hs _ he).2
  exact phase_unique ht hr hk (by linarith [h.he.1,h.width])
    (by linarith [h.he.2,h.width]) hd hd'

theorem integral_jump {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
    {μ : Measure ι} {ν : Measure κ} [NeZero μ] [NeZero ν]
    {f : ι → ℂ} {g : κ → ℂ} {φ : ι → ℝ} {ψ : κ → ℝ}
    {s t : ℝ → Prop} {l u : ℝ} (hk : 0 < k)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hφ : ∀ᵐ i ∂μ, Phase (f i) (φ i / k) ∧ s (φ i))
    (hψ : ∀ᵐ j ∂ν, Phase (g j) (ψ j / k) ∧ t (ψ j))
    (hs : ∀ x, s x → l ≤ x ∧ x ≤ u) (ht : ∀ x, t x → l ≤ x ∧ x ≤ u)
    (hw : u-l < k) :
    ∃ a e, ∃ h : Jump k a e s t, h.z = (∫ i, f i ∂μ) ∧ h.w = (∫ j, g j ∂ν) := by
  obtain ⟨a,ha,ha'⟩ := integral_bounds hk hf hφ hs hw
  obtain ⟨b,hb,hb'⟩ := integral_bounds hk hg hψ ht hw
  have ord := fun {x y : ℝ} (h : x ≤ y) => (div_le_div_iff_of_pos_right hk).mpr h
  obtain ⟨c,hc,hl,hu⟩ := ha.add hb (ord (ha'.lower fun _ h => (hs _ h).1))
    (ord (ha'.upper fun _ h => (hs _ h).2)) (ord (hb'.lower fun _ h => (ht _ h).1))
    (ord (hb'.upper fun _ h => (ht _ h).2)) (by rw [← sub_div,div_lt_one hk]; exact hw)
  refine ⟨a,c*k,⟨_,_,b,l,u,ha,hb,?_,ha',hb',hs,ht,?_,hw⟩,rfl,rfl⟩
  · rwa [mul_div_cancel_right₀ _ hk.ne']
  · exact ⟨(div_le_iff₀ hk).mp hl,(le_div_iff₀ hk).mp hu⟩

theorem range_interval {s : ℝ → Prop} {d : ℝ} (hn : ∃ x, s x)
    (h : ∀ x, s x → ∀ y, s y → x-y ≤ d) :
    ∃ l, ∀ x, s x → l ≤ x ∧ x ≤ l+d := by
  obtain ⟨y,hy⟩ := hn
  have hb : BddBelow {x | s x} := ⟨y-d,fun x hx => by linarith [h y hy x hx]⟩
  refine ⟨sInf {x | s x},fun x hx => ⟨csInf_le hb hx,?_⟩⟩
  apply sub_le_iff_le_add.mp
  exact le_csInf ⟨y,hy⟩ (fun z hz => by linarith [h x hx z hz])

end HeunSpectralTrees.LowContact
