module

public import HeunSpectralTrees.Geometry.TipLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signs on each side of a bisector -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

theorem nearest_sides (ho : TipOrder k Q ξ d Γ α β) (i : Fin d) {τ : ℝ}
    (hτ : |τ| < tipRadius α i)
    (hn : TipNearest k Q ξ (phase (tipMiddle α i + τ)) γ a) :
    (0 < τ → 0 < a) ∧ (τ < 0 → a < 0) := by
  obtain ⟨h₁,h₂⟩ := ho.departures.radius i
  have h₃ := abs_lt.mp hτ
  have h₄ := hn.2.2.1
  rw [← phase_add] at h₄
  have h₅ := ho.no_inside i (u := tipMiddle α i + τ + a) (γ := γ)
  rw [← tip_left_eq,← tip_right_eq] at h₅
  constructor
  · intro ht
    have he : initialDirection ξ (Γ (nextFin i)).val =
        phase (tipMiddle α i + τ) * phase (tipRadius α i - τ) := by
      rw [← phase_add,show tipMiddle α i+τ+(tipRadius α i-τ) =
        tipMiddle α i+tipRadius α i by ring,tip_right_eq,liftedAngle,ho.initial_next]
    have h := hn.2.2.2 _ (Γ _).property _ ⟨by linarith [Real.pi_pos],by linarith⟩ he
    rw [abs_of_pos (show 0 < tipRadius α i - τ by linarith)] at h
    by_contra! ha
    exact h₅ ⟨by linarith [(abs_le.mp h).1],by linarith⟩ hn.1 h₄.symm
  · intro ht
    have he : initialDirection ξ (Γ i).val =
        phase (tipMiddle α i + τ) * phase (-tipRadius α i - τ) := by
      rw [← phase_add,show tipMiddle α i+τ+(-tipRadius α i-τ) =
        tipMiddle α i-tipRadius α i by ring,tip_left_eq,liftedAngle,ho.initial]
    have h := hn.2.2.2 _ (Γ i).property _ ⟨by linarith,by linarith [Real.pi_pos]⟩ he
    rw [abs_of_neg (show -tipRadius α i - τ < 0 by linarith)] at h
    by_contra! ha
    exact h₅ ⟨by linarith,by linarith [(abs_le.mp h).2]⟩ hn.1 h₄.symm

theorem phase_side (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (ha : a ∈ Icc (-π) π) :
    let z := phase (collisionExponent k m * a / coneExponent k)
    (0 < a → 0 < z.im) ∧ (a < 0 → z.im < 0) := by
  have hc := coneExponent_pos k
  have hα := collisionExponent_pos hk hm
  have hα' : collisionExponent k m < coneExponent k :=
    (root_exponent_le k hm').trans_lt (by
      unfold coneExponent
      have : 0 < 1/(k:ℝ) := by positivity
      linarith)
  have hu := mul_lt_mul_of_pos_right hα' Real.pi_pos
  dsimp only [phase]
  rw [Complex.exp_ofReal_mul_I_im]
  constructor
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hc).mpr
      (by nlinarith [ha.2]))
  · intro h
    rw [← neg_pos,← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hα h) hc)) (by rw [← neg_div,div_lt_iff₀ hc]; nlinarith [ha.1])

def departureSide (ξ b : ℂ) (γ : ℝ → ℂ) : ℝ :=
  (initialDirection (ξ+b) γ / unitDirection b).im

theorem RootInput.side (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) {τ : ℝ} (hτ : |τ| < tipRadius α i)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun j => unitDirection (u j)) l (𝓝 (phase (tipMiddle α i + τ)))) :
    ∀ᶠ j in l, ∀ δ, IsShortestRay k Q (ξ+u j) δ →
      (0 < τ → 0 < departureSide ξ (u j) δ) ∧ (τ < 0 → departureSide ξ (u j) δ < 0) := by
  classical
  by_contra h
  obtain ⟨L,hL,hbad⟩ := bad_ultrafilter h
  simp only [not_forall] at hbad
  obtain ⟨G,hg₀,hg⟩ := Filter.eventually_iff_exists_mem.mp hbad
  choose! F hf using fun j hj => hg j hj
  have h₀ : ∀ᶠ j in L, j ∈ G := hg₀
  have h₁ := h₀.mono fun j hj => (hf j hj).1
  obtain ⟨δ,γ,a,hn,hl⟩ := H.nearest L (hb.mono_left hL) h₁ (hv.mono_left hL)
  have h₂ := nearest_sides ho i hτ hn
  have h₃ := phase_side H.hk H.hm H.hm' hn.2.1
  have h₄ := (Complex.continuous_im.tendsto _).comp hl.2.2.2.2.2.2
  have h₅ : ∀ᶠ j in L, (0 < τ → 0 < departureSide ξ (u j) (F j)) ∧
      (τ < 0 → departureSide ξ (u j) (F j) < 0) := by
    rcases lt_trichotomy 0 τ with h|h|h
    · exact (h₄.eventually_const_lt (h₃.1 (h₂.1 h))).mono
        fun _ hj => ⟨fun _ => hj,fun hh => False.elim (h.not_ge hh.le)⟩
    · subst τ
      simp
    · exact (h₄.eventually_lt_const (h₃.2 (h₂.2 h))).mono
        fun _ hj => ⟨fun hh => False.elim (h.not_ge hh.le),fun _ => hj⟩
  obtain ⟨j,hj,hj'⟩ := (h₀.and h₅).exists
  exact (hf j hj).2 hj'

end HeunSpectralTrees.Geometry
