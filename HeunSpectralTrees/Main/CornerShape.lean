module

public import HeunSpectralTrees.Main.CornerPair
import Mathlib.Tactic.Linarith

/-! # A parameter and a direction on each side of the local envelope -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {F : LocalRay k Q t → ℂ → ℂ}
    {i j : LocalRay k Q t} {z : ℝ → ℂ}

def FollowsSide (F : LocalRay k Q t → ℂ → ℂ) (i j : LocalRay k Q t)
    (z : ℝ → ℂ) (u : ℝ) : Prop :=
  AnalyticAt ℝ z u ∧ actionChart (F i) (F j) t (z u) = (u:ℂ)*I ∧
    (0 < u → ∃ γ δ, OrientedPair k Q (z u) (deriv z u) γ δ ∧
      phase (exitAngle i j-u) = terminalDirection γ / terminalDirection δ)

theorem FollowsSide.on_half {u : ℝ} (h : FollowsSide F i j z u) (hu : 0 < u) :
    OnHalf F t i j (z u) := by
  simp [OnHalf,h.2.1,hu]

theorem FollowsSide.injective {u v : ℝ} (h : FollowsSide F i j z u)
    (h' : FollowsSide F i j z v) (he : z u = z v) : u = v := by
  have h₁ := h.2.1
  rw [he,h'.2.1] at h₁
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero h₁.symm)

theorem FollowsSide.gap {r : ℝ} (hr : r ≤ exitAngle i j) (ha : exitAngle i j < 2*π)
    (hf : 0 < r)
    (g : ℝ → ℝ) (hg : ∀ u ∈ Ioo (0:ℝ) r,
      g u ∈ Ioo (0:ℝ) 1 ∧ phase (2*π*g u) = phase (exitAngle i j-u)) :
    Tendsto g (𝓝[>] 0) (𝓝 (exitAngle i j/(2*π))) := by
  have hh : 0 < 2*π := by positivity
  have ht : Tendsto (fun u : ℝ ↦ (exitAngle i j-u)/(2*π)) (𝓝[>] 0)
      (𝓝 (exitAngle i j/(2*π))) := by
    have ht := ((show Continuous (fun u : ℝ ↦ (exitAngle i j-u)/(2*π)) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [sub_zero] using ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT hf] with u hu
  obtain ⟨h₁,h₂⟩ := hg u hu
  rw [div_eq_iff hh.ne',mul_comm (g u)]
  exact (phase_inj_of_Ioo ⟨mul_pos hh h₁.1,by simpa using (mul_lt_mul_of_pos_left h₁.2 hh)⟩
    ⟨sub_pos.mpr (hu.2.trans_le hr),(sub_lt_self _ hu.1).trans ha⟩ h₂).symm

theorem SideField.shape [Finite (LocalRay k Q t)] (hF : SideField k Q t F)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hr : RegularCorner F t) (hs : IsSide F t i j) :
    ∃ z : ℝ → ℂ, z 0 = t ∧ (∀ᶠ u in 𝓝 0, FollowsSide F i j z u) ∧
      ∀ᶠ x in 𝓝 t, OnHalf F t i j x → z (actionChart (F i) (F j) t x).im = x := by
  obtain ⟨z,h₀,ha,hb⟩ := hr.arc hs.1
  have hc : Tendsto z (𝓝 0) (𝓝 t) := h₀ ▸ ha.self_of_nhds.1.continuousAt.tendsto
  refine ⟨z,h₀,?_,hb⟩
  filter_upwards [ha,hc.eventually (hF.oriented hk hd hQ hm ht hr hs)] with u hu hw
  exact ⟨hu.1,hu.2.1,fun h ↦ hw _ _ h hu.2.1 hu.2.2⟩

end HeunSpectralTrees.Planar
