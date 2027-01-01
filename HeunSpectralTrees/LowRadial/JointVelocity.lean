module

public import HeunSpectralTrees.LowRadial.JointRoot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Recovering a jointly continuous velocity from its power and an interior chord -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology MeasureTheory LowContact.Motion
open scoped Interval
noncomputable section

variable {k : ℕ}

theorem joint_velocity {γ V : ℝ → ℝ → ℂ} (hk : 0 < k)
    (hc : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (unit ×ˢ unit))
    (hi : ∀ t ∈ unit, InjOn (γ t) core)
    (hd : ∀ t ∈ unit, ∀ s ∈ core, HasDerivAt (γ t) (V t s) s)
    (hv : ∀ t ∈ unit, ContinuousOn (V t) core)
    (hn : ∀ t ∈ unit, ∀ s ∈ core, V t s ≠ 0)
    (hp : ContinuousOn (fun p : ℝ × ℝ => (V p.1 p.2)^k) (unit ×ˢ core)) :
    ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (unit ×ˢ core) := by
  obtain ⟨R,hR,he⟩ := strip_root (k := k) hk hp
    (fun p h => pow_ne_zero _ (hn _ h.1 _ h.2))
  have hdv (t) (ht : t ∈ unit) : ∃ c : ℂ, ∀ s ∈ core, V t s = c * R (t,s) :=
    equal_roots_on_core hk (hv t ht)
      (hR.comp (f := fun s => (t,s)) (by fun_prop) (fun _ hs => ⟨ht,hs⟩))
      (fun s hs => (he (t,s) ⟨ht,hs⟩).2) (fun s hs => (he (t,s) ⟨ht,hs⟩).1.symm)
  obtain ⟨a,b,ha,hb,hab⟩ : ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ a < b :=
    ⟨1/3,2/3,by norm_num⟩
  have ha' : a ∈ core := ⟨ha,hab.trans hb⟩
  have hb' : b ∈ core := ⟨ha.trans hab,hb⟩
  have hsub : [[a,b]] ⊆ core := by
    rw [uIcc_of_le hab.le]
    exact fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  let I (t : ℝ) := ∫ s in a..b, R (t,s)
  let Δ (t : ℝ) := γ t b - γ t a
  have hchord (t) (ht : t ∈ unit) : I t ≠ 0 ∧ ∀ s ∈ core, V t s = Δ t / I t * R (t,s) := by
    obtain ⟨c,hc'⟩ := hdv t ht
    have hΔ : Δ t = c * I t := by
      have hf : ∫ s in a..b, V t s = γ t b - γ t a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hd _ ht s (hsub hs)) ((hv _ ht).mono hsub).intervalIntegrable
      unfold Δ I
      rw [← hf,← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun s hs => hc' _ (hsub hs))
    have hI : I t ≠ 0 := by
      intro e
      have heq : γ t b = γ t a := sub_eq_zero.mp (hΔ.trans (by rw [e,mul_zero]))
      exact hab.ne (hi _ ht ha' hb' heq.symm)
    exact ⟨hI,fun s hs => by rw [hΔ,mul_div_cancel_right₀ _ hI];exact hc' s hs⟩
  have hγ (s) (hs : s ∈ core) : ContinuousOn (fun t => γ t s) unit :=
    hc.comp (f := fun t => (t,s)) (by fun_prop) (fun _ ht => ⟨ht,mem_Icc_of_Ioo hs⟩)
  have hq : ContinuousOn (fun t => Δ t / I t) unit :=
    ((hγ _ hb').sub (hγ _ ha')).div (strip_integral hR ha hb hab.le) (fun t ht => (hchord t ht).1)
  exact ((hq.comp (f := Prod.fst) continuous_fst.continuousOn (fun _ h => h.1)).mul hR).congr
    fun p h => (hchord _ h.1).2 _ h.2

end
end HeunSpectralTrees.LowRadial
