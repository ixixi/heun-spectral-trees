module

public import HeunSpectralTrees.Spatial.Prefix
public import HeunSpectralTrees.Spatial.Pair

@[expose] public section

/-! # Independent cutoff mixtures via supporting affine functions -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory

noncomputable section

variable {a b w h d : ℝ → ℝ} {A M N : ℝ}

/-- The mass under h is at most one. The inequality permits a zero component. -/
structure Mixture (h a : ℝ → ℝ) : Prop extends Bounded a where
  tail : IsTail a
  total : (∫ x, h x*a x) ≤ 1

theorem Mixture.linear {f : ℝ → ℝ} (ha : Mixture h a) (hh : Integrable h)
    (hf : Integrable f) (hd : ∀ t, 0 < d t) (he : ∀ t, (∫ x in Iic t, h x) = d t)
    (hM : 0 ≤ M) (hc : ∀ t, (∫ x, f x*spike d t x) ≤ M) :
    (∫ x, f x*a x) ≤ M := by
  have hl (t : ℝ) : (∫ x in Iic t, f x-M*h x) ≤ 0 := by
    rw [integral_sub hf.integrableOn (hh.const_mul M).integrableOn,integral_const_mul,he]
    have hs := hc t
    rw [spike_integral,div_le_iff₀ (hd t)] at hs
    exact sub_nonpos.mpr hs
  have h₀ := ha.tail.test (hf.sub (hh.const_mul M)) hl
  change (∫ x, (f x-M*h x)*a x) ≤ 0 at h₀
  simp only [sub_mul,mul_assoc] at h₀
  rw [integral_sub (ha.toBounded.integral hf)
    ((ha.toBounded.integral hh).const_mul M),integral_const_mul] at h₀
  exact (sub_nonpos.mp h₀).trans (mul_le_of_le_one_right hM ha.total)

def energy (w : ℝ → ℝ) (A : ℝ) (a b : ℝ → ℝ) :=
  ∫ t, w t * core A (a t) (b t)

def offset (w : ℝ → ℝ) (A : ℝ) (a b : ℝ → ℝ) (t : ℝ) :=
  w t * (A*(b t*b t)+(-A)*(a t*a t))

def tangent (w : ℝ → ℝ) (A : ℝ) (a b : ℝ → ℝ) (t : ℝ) :=
  w t * ((2*A)*a t+(pairBound-2*A)*b t)

theorem energy_swap (w : ℝ → ℝ) (A : ℝ) (a b : ℝ → ℝ) :
    energy w A b a = energy w A a b := by
  unfold energy
  simp only [core_swap A _ _]

theorem offset_integrable (hw : Integrable w) (ha : Bounded a) (hb : Bounded b) (A : ℝ) :
    Integrable (offset w A a b) :=
  (((Bounded.const A).mul (hb.mul hb)).add ((Bounded.const (-A)).mul (ha.mul ha))).integral hw

theorem tangent_integrable (hw : Integrable w) (ha : Bounded a) (hb : Bounded b) (A : ℝ) :
    Integrable (tangent w A a b) :=
  (((Bounded.const (2*A)).mul ha).add ((Bounded.const (pairBound-2*A)).mul hb)).integral hw

theorem energy_integrable (hw : Integrable w) (ha : Bounded a) (hb : Bounded b) (A : ℝ) :
    Integrable (fun t => w t * core A (a t) (b t)) := by
  have h := (offset_integrable hw ha hb A).add (ha.integral (tangent_integrable hw ha hb A))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, offset, tangent, core]
  ring

theorem energy_identity (hw : Integrable w) (ha : Bounded a) (hb : Bounded b) (A : ℝ) :
    energy w A a b = (∫ t, offset w A a b t) + ∫ t, tangent w A a b t*a t := by
  rw [← integral_add (offset_integrable hw ha hb A)
    (ha.integral (tangent_integrable hw ha hb A))]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  unfold offset tangent core
  ring

theorem energy_support {c : ℝ → ℝ} (hw : Integrable w) (hw' : ∀ t, 0 ≤ w t)
    (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (hA : 0 ≤ A) :
    (∫ t, offset w A a b t) + (∫ t, tangent w A a b t*c t) ≤ energy w A c b := by
  have h₁ := offset_integrable hw ha hb A
  have h₂ := hc.integral (tangent_integrable hw ha hb A)
  rw [← integral_add h₁ h₂]
  apply integral_mono (h₁.add h₂) (energy_integrable hw hc hb A)
  intro t
  simp only [Pi.add_apply,offset,tangent,core]
  linarith only [mul_nonneg (mul_nonneg (hw' t) hA) (sq_nonneg (a t-c t))]

theorem energy_replace (hh : Integrable h) (hd : ∀ t, 0 < d t)
    (he : ∀ t, (∫ x in Iic t, h x) = d t) (hw : Integrable w) (hw' : ∀ t, 0 ≤ w t)
    (hA : 0 ≤ A) (ha : Mixture h a) (hb : Bounded b)
    (h₀ : energy w A (fun _ => 0) b ≤ M)
    (hc : ∀ t, energy w A (spike d t) b ≤ M) :
    energy w A a b ≤ M := by
  have hp := energy_support hw hw' ha.toBounded hb (Bounded.const 0) hA
  have hbase : (∫ t, offset w A a b t) ≤ M := by simpa using hp.trans h₀
  rw [energy_identity hw ha.toBounded hb]
  apply le_sub_iff_add_le'.mp
  apply ha.linear hh (tangent_integrable hw ha.toBounded hb A) hd he (sub_nonneg.mpr hbase)
  intro t
  exact le_sub_iff_add_le'.mpr
    ((energy_support hw hw' ha.toBounded hb (spike_bounded d t) hA).trans (hc t))

theorem energy_mixture (hh : Integrable h) (hd : ∀ t, 0 < d t)
    (he : ∀ t, (∫ x in Iic t, h x) = d t) (hw : Integrable w) (hw' : ∀ t, 0 ≤ w t)
    (hA : 0 ≤ A) (ha : Mixture h a) (hb : Mixture h b) (hM : 0 ≤ M)
    (h₁ : ∀ t, energy w A (spike d t) (fun _ => 0) ≤ M)
    (h₂ : ∀ t s, energy w A (spike d t) (spike d s) ≤ M) :
    energy w A a b ≤ M := by
  apply energy_replace hh hd he hw hw' hA ha hb.toBounded
  · rw [energy_swap]
    exact energy_replace hh hd he hw hw' hA hb (Bounded.const 0)
      (by simpa [energy,core] using hM) h₁
  · intro t
    rw [energy_swap]
    apply energy_replace hh hd he hw hw' hA hb (spike_bounded d t)
    · rw [energy_swap]; exact h₁ t
    · exact fun s => h₂ s t

end
end HeunSpectralTrees.Spatial
