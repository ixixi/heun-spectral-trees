module

public import HeunSpectralTrees.Selection.GlueNormal
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp

/-!
# Single-valued coefficient of the planar development
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U : Set ℂ} {a z : ℂ} {B P : ℂ → ℂ}

def tipPreimage (k : ℕ) (a z : ℂ) := (z-a)^((k:ℂ)⁻¹)

def tipQuotient (k : ℕ) (a : ℂ) (B P : ℂ → ℂ) (z : ℂ) :=
  if z = a then (k:ℂ)*B a / ((k-1:ℕ):ℂ)
  else P (tipPreimage k a z) / (tipPreimage k a z)^(k-1)

theorem tipPreimage_right (hk : 0 < k) (a z : ℂ) :
    tipLift k a (tipPreimage k a z) = z := by
  rw [tipLift,tipPreimage,Complex.cpow_nat_inv_pow _ hk.ne',add_sub_cancel]

theorem tipPreimage_tendsto (hk : 0 < k) (a : ℂ) :
    Tendsto (tipPreimage k a) (𝓝 a) (𝓝 0) := by
  intro S hs
  have ho := ((tipLift_closed hk a) (interior S)ᶜ isOpen_interior.isClosed_compl).isOpen_compl
  have ha : a ∈ (tipLift k a '' (interior S)ᶜ)ᶜ := by
    rintro ⟨u,hu,h⟩
    have hz : u^k = 0 := add_eq_left.mp h
    exact hu (eq_zero_of_pow_eq_zero hz ▸ mem_interior_iff_mem_nhds.mpr hs)
  change ∀ᶠ y in 𝓝 a, tipPreimage k a y ∈ S
  filter_upwards [ho.mem_nhds ha] with y hy
  apply interior_subset
  by_contra hn
  exact hy ⟨_,hn,tipPreimage_right hk a y⟩

theorem TipDevelopment.quotient_at_tip (h : TipDevelopment k a B P U)
    (hk : 2 ≤ k) (hu : IsOpen U) (ha : a ∈ U) (hb : AnalyticAt ℂ B a) :
    AnalyticAt ℂ (tipQuotient k a B P) a ∧
      ((k-1:ℕ):ℂ)*tipQuotient k a B P a = (k:ℂ)*B a := by
  obtain ⟨G,hG,h₀,he⟩ := h.normal_form hk hu ha hb
  have hn : ((k-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show k-1 ≠ 0 by omega)
  have hz : tipQuotient k a B P a = G 0 := by
    rw [tipQuotient,ite_eq_left rfl,← h₀,mul_div_cancel_left₀ _ hn]
  refine ⟨?_,by rw [hz,h₀]⟩
  have hh : AnalyticAt ℂ (fun z ↦ G (z-a)) a :=
    (show AnalyticAt ℂ G (a-a) by rwa [sub_self]).comp
      (f := fun z ↦ z-a) (analyticAt_id.sub analyticAt_const)
  apply hh.congr
  have hk' : 0 < k := by omega
  filter_upwards [(tipPreimage_tendsto hk' a).eventually he] with z hj
  by_cases hza : z = a
  · simp [hza,hz]
  have hp : tipPreimage k a z ^ k = z-a := Complex.cpow_nat_inv_pow _ hk'.ne'
  have hn' : tipPreimage k a z ≠ 0 := fun h ↦
    sub_ne_zero.mpr hza (by rw [← hp,h,zero_pow hk'.ne'])
  simp [tipQuotient,hza,hj,hp,pow_ne_zero _ hn']

theorem TipDevelopment.quotient_pullback (h : TipDevelopment k a B P U)
    (hk : 2 ≤ k) (hu : IsOpen U) (hc : IsPreconnected U) (ha : a ∈ U)
    {u : ℂ} (hx : tipLift k a u ∈ U) :
    u^(k-1)*tipQuotient k a B P (tipLift k a u) = P u := by
  have hk' : 0 < k := by omega
  by_cases h₀ : u = 0
  · rw [h₀,h.1,zero_pow (show k-1 ≠ 0 by omega),zero_mul]
  let v := tipPreimage k a (tipLift k a u)
  have hv : v^k = u^k := add_left_cancel (tipPreimage_right hk' a (tipLift k a u))
  have hv' : v ≠ 0 := fun e ↦ pow_ne_zero k h₀ (by rw [← hv,e,zero_pow hk'.ne'])
  have he : (v/u)^k = 1 := by rw [div_pow,hv,div_self (pow_ne_zero _ h₀)]
  have hh := h.rotate hk hu hc ha he u hx
  rw [div_mul_cancel₀ _ h₀] at hh
  rw [tipQuotient,ite_eq_right (fun he : tipLift k a u = a ↦ pow_ne_zero k h₀ (add_eq_left.mp he))]
  change u^(k-1)*(P v / v^(k-1)) = P u
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega),← hv,← hh]
  rw [show v^k = v*v^(k-1) by rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega)]]
  field_simp

end HeunSpectralTrees.Selection
