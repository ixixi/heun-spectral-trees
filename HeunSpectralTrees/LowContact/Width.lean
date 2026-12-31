module
public import HeunSpectralTrees.LowContact.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! # The length of the phase interval on a radial segment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

structure Band (f : ℝ → ℝ) where
  l : ℝ
  u : ℝ
  hl : l ≤ 0
  hu : 0 ≤ u
  width : u-l ≤ 1
  holds : ∀ t : ℝ, 0 < t → l ≤ f t ∧ f t ≤ u

theorem step_band {f : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → f t=0 ∨ f t=1) :
    Nonempty (Band f) :=
  ⟨0,1,le_rfl,zero_le_one,by norm_num,fun t ht => by rcases h t ht with e|e <;> rw [e] <;> norm_num⟩

theorem radial_band {Q P : ℂ} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ b : Band (fun t : ℝ => δ P (t*Q)), (Q/P).arg ≠ 0 → b.u-b.l < 1 := by
  let a := (Q/P).arg/π
  have ha : -1 < a := (lt_div_iff₀ pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg (Q/P)])
  have ha' : a ≤ 1 := (div_le_one pi_pos).mpr (Complex.arg_le_pi _)
  have h : Phase (Q/P) a := phase_arg (div_ne_zero hq hp)
  rcases lt_trichotomy a 0 with e|e|e
  · refine ⟨⟨-(1+a),0,by linarith,le_rfl,by linarith,?_⟩,fun _ => by dsimp;linarith⟩
    intro t ht
    rw [δ,mul_div_assoc]
    exact ⟨((h.scale ht).delta_neg ha e).1.le,((h.scale ht).delta_neg ha e).2.le⟩
  · have hz : (Q/P).arg = 0 := (div_eq_zero_iff.mp e).resolve_right pi_pos.ne'
    refine ⟨⟨-1,0,by norm_num,le_rfl,by norm_num,?_⟩,fun he => False.elim (he hz)⟩
    intro t ht
    have he : Q/P = (‖Q/P‖:ℂ) := by simpa [e,turn_zero] using h.2
    rw [δ,mul_div_assoc,he,← Complex.ofReal_mul,delta_on_real]
    split <;> norm_num
  · refine ⟨⟨0,1-a,le_rfl,by linarith,by linarith,?_⟩,fun _ => by dsimp;linarith⟩
    intro t ht
    rw [δ,mul_div_assoc]
    exact (h.scale ht).delta_back e ha'

theorem sum_bands {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (b : ∀ i, Band (f i)) (h : ∃ i ∈ s, (b i).u-(b i).l < 1) :
    ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧ u-l < s.card ∧
      ∀ t : ℝ, 0 < t → l ≤ (∑ i ∈ s, f i t) ∧ (∑ i ∈ s, f i t) ≤ u := by
  refine ⟨∑ i ∈ s, (b i).l,∑ i ∈ s, (b i).u,Finset.sum_nonpos fun i _ => (b i).hl,
    Finset.sum_nonneg fun i _ => (b i).hu,?_,fun t ht => ?_⟩
  · rw [← Finset.sum_sub_distrib]
    have he := Finset.sum_lt_sum (s := s) (g := fun _ => (1:ℝ))
      (fun i _ => (b i).width) h
    simpa using he
  · exact ⟨Finset.sum_le_sum fun i _ => ((b i).holds t ht).1,
      Finset.sum_le_sum fun i _ => ((b i).holds t ht).2⟩

theorem radial_width {ι : Type*} (s : Finset ι) {X : ι → ℂ} {Q : ℂ}
    (hx : ∀ i, X i ≠ 0) (hq : Q ≠ 0) (h : ∃ i ∈ s, (Q/X i).arg ≠ 0) :
    ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧ u-l < s.card ∧
      ∀ t : ℝ, 0 < t → l ≤ (∑ i ∈ s, δ (X i) (t*Q)) ∧
        (∑ i ∈ s, δ (X i) (t*Q)) ≤ u := by
  choose b hb using fun i => radial_band (hx i) hq
  obtain ⟨i,hi,he⟩ := h
  exact sum_bands s b ⟨i,hi,hb i he⟩

end HeunSpectralTrees.LowContact
