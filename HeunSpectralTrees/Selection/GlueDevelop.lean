module

public import HeunSpectralTrees.Selection.GlueAnalytic
public import HeunSpectralTrees.Selection.GlueTip
import Mathlib.Tactic.FieldSimp

/-!
# A single-valued solution of the developing equation in each actual sector
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Classical
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {ξ : Fin (k+1) → ℂ} {t w a : ℂ} {ι : Type*}
    {Γ : ι → ℝ → ℂ} {U : Set ℂ}

def remainingProduct (ξ : Fin (k+1) → ℂ) (j : Fin (k+1)) (z : ℂ) :=
  ∏ i ∈ Finset.univ.erase j, (z - ξ i)

theorem remainingProduct_factor (ξ : Fin (k+1) → ℂ) (j : Fin (k+1)) (z : ℂ) :
    (z-ξ j) * remainingProduct ξ j z = (rootPolynomial ξ).eval z := by
  rw [eval_rootPolynomial,remainingProduct]
  exact Finset.mul_prod_erase _ (fun i ↦ z - ξ i) (Finset.mem_univ j)

theorem remainingProduct_analytic (ξ : Fin (k+1) → ℂ) (j : Fin (k+1)) (z : ℂ) :
    AnalyticAt ℂ (remainingProduct ξ j) z := by
  unfold remainingProduct
  apply Finset.analyticAt_fun_prod
  exact fun _ _ ↦ analyticAt_id.sub analyticAt_const

structure SectorDevelopment (k : ℕ) (Q : ℂ[X]) (t a : ℂ) (U : Set ℂ)
    (B G : ℂ → ℂ) : Prop where
  tip : a ∈ U
  analytic_B : AnalyticOnNhd ℂ B U
  analytic_G : AnalyticOnNhd ℂ G U
  nonzero : ∀ z ∈ U, B z ≠ 0
  power : ∀ z ∈ U, (B z)^k * Q.eval z = (z-t)*(z-a)
  euler : ∀ z ∈ U, ((k-1:ℕ):ℂ)*G z + (k:ℂ)*(z-a)*deriv G z = (k:ℂ)*B z

theorem SectorDevelopment.tip_nonzero {B G : ℂ → ℂ}
    (h : SectorDevelopment k Q t a U B G) (hk : 0 < k) : G a ≠ 0 := by
  have he := h.euler a h.tip
  intro hh
  rw [hh,mul_zero,sub_self,mul_zero,zero_mul,zero_add] at he
  exact mul_ne_zero (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0) (h.nonzero _ h.tip) he.symm

theorem develop_component (hk : 2 ≤ k) (hu : IsOpen U) (hc : IsPreconnected U)
    (hn : NoHoles U) (ht : t ∉ U) {l : Fin (k+1)} (hl : ξ l ∈ U)
    (hs : ∀ i, ξ i ∈ U → i = l) :
    ∃ B G, SectorDevelopment k (rootPolynomial ξ) t (ξ l) U B G := by
  have hk' : 0 < k := by omega
  let R := remainingProduct ξ l
  have hr (z) (hz : z ∈ U) : R z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr fun he ↦ (Finset.mem_erase.mp hi).1 (hs i (he ▸ hz))
  let f := fun z ↦ (z-t)/R z
  have hf : AnalyticOnNhd ℂ f U :=
    fun z hz ↦ (analyticAt_id.sub analyticAt_const).div (remainingProduct_analytic ξ l z) (hr z hz)
  have hn' (z) (hz : z ∈ U) : f z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ht)) (hr z hz)
  obtain ⟨B,hB,hpow⟩ := hn.exists_root hu hc hl hf hn' hk'
  obtain ⟨P,hP⟩ := develop_tip hk' hu hn hl hB
  refine ⟨B,tipQuotient k (ξ l) B P,hl,hB,hP.quotient_analytic hk hu hc hl (hB _ hl),
    ?_,?_,fun z hz ↦ hP.quotient_euler hk hu hc hl (hB _ hl) hz⟩
  · intro z hz he
    exact hn' z hz (by rw [← hpow z hz,he,zero_pow hk'.ne'])
  · intro z hz
    rw [hpow z hz,← remainingProduct_factor ξ l z]
    have h := hr z hz
    change (z-t) / R z * ((z-ξ l)*R z) = _
    field_simp

theorem develop_sector [Finite ι] (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 2 ≤ k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hfull : Nat.card ι = k+1)
    (hw : w ∈ rayComplement Γ) :
    ∃ l B G, SectorDevelopment k (rootPolynomial ξ) t (ξ l)
      (connectedComponentIn (rayComplement Γ) w) B G := by
  have hk' : 0 < k := by omega
  have : Nonempty ι := (Nat.card_pos_iff.mp (show 0 < Nat.card ι by omega)).1
  obtain ⟨l,hl,hs⟩ := unique_sector_root hγ hinj hk' hm ht hfull hw
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hu := (open_rayComplement hγ hk' hd hQ hm).connectedComponentIn (x := w)
  have hn := sector_no_holes hγ hinj hk' hd hQ hm w
  refine ⟨l,develop_component hk hu isPreconnected_connectedComponentIn hn ?_ hl hs⟩
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (connectedComponentIn_subset _ _ h) i ⟨0,(hγ i).1 _ le_rfl⟩

end HeunSpectralTrees.Selection
