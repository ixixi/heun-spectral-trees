module

public import HeunSpectralTrees.Geometry.Sample
public import HeunSpectralTrees.Geometry.TipCount
public import HeunSpectralTrees.Geometry.RayCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial directions and separation after a common rotation -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


def initialDirection (a : ℂ) (γ : ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] 0) (fun s => unitDirection (γ s-a))

theorem IsShortestRay.initial_direction (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => unitDirection (γ s-ξ)) (𝓝[>] 0) (𝓝 (initialDirection ξ γ)) := by
  obtain ⟨P,h,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero ξ
  have hp : P.eval ξ ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  have hm := hM ξ
  have hn : Q.rootMultiplicity ξ + (k-Q.rootMultiplicity ξ+1) = k+1 := by omega
  obtain ⟨_,_,hlabel⟩ := cancelled_labels hk hd hQ hM h hp hn
  have hh := (hlabel ⟨γ,hγ⟩).2.1
  unfold initialDirection
  rw [hh.limUnder_eq]
  exact hh

theorem initial_direction_label {t : ℂ} (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    initialDirection t γ ^ (k+1) = unitDirection (Q.eval t) := by
  obtain ⟨D,_,hlabel⟩ := ray_labels hk hd hQ hM hq
  obtain ⟨he,hl,_⟩ := hlabel ⟨γ,hγ⟩
  unfold initialDirection
  rw [hl.limUnder_eq]
  exact mem_departureDirections.mp he

theorem initial_direction_inj {t : ℂ} (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (he : initialDirection t γ = initialDirection t δ) : γ = δ := by
  obtain ⟨D,hD,hlabel⟩ := ray_labels hk hd hQ hM hq
  have h₁ := (hlabel ⟨γ,hγ⟩).2.1
  have h₂ := (hlabel ⟨δ,hδ⟩).2.1
  unfold initialDirection at he
  rw [h₁.limUnder_eq,h₂.limUnder_eq] at he
  exact congrArg Subtype.val (hD he)

theorem rotating_labels_equal {F : ι → ℝ → ℂ} {d : ℂ}
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hne : d ≠ 0)
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hf : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (F i))
    (hq : ∀ᶠ i in l, Q.eval (ξ+u i) ≠ 0)
    (h₁ : Tendsto (fun i => initialDirection (ξ+u i) (G i) / unitDirection (u i)) l (𝓝 d))
    (h₂ : Tendsto (fun i => initialDirection (ξ+u i) (F i) / unitDirection (u i)) l (𝓝 d)) :
    G =ᶠ[l] F := by
  have h₃ := h₁.div h₂ hne
  rw [div_self hne] at h₃
  filter_upwards [hg,hf,hq,h₂.eventually_ne hne,eventually_one_power (Nat.succ_pos k)
    (w := 1) h₃] with i hi hj hq' hn he
  apply initial_direction_inj hi hj hk hd hQ hM hq'
  simp only [Pi.div_apply,Nat.succ_eq_add_one] at he
  have h₄ := he (by
    rw [div_pow,div_pow,div_pow,initial_direction_label hi hk hd hQ hM hq',
      initial_direction_label hj hk hd hQ hM hq']
    apply div_self
    rw [← initial_direction_label hj hk hd hQ hM hq',← div_pow]
    exact pow_ne_zero _ hn)
  have hz : unitDirection (u i) ≠ 0 := by
    intro hz
    exact hn (by rw [hz,div_zero])
  exact (div_left_inj' hz).mp ((div_eq_one_iff_eq hn).mp h₄)

end HeunSpectralTrees.Geometry
