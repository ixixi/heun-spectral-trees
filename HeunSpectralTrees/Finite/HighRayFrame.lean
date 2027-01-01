module

public import HeunSpectralTrees.Finite.HighRayScale
public import HeunSpectralTrees.Geometry.Count
public import HeunSpectralTrees.Geometry.Phase

@[expose] public section

/-! # A single choice of scale from the ordered initial directions -/

namespace HeunSpectralTrees.Finite.High

open Geometry Set Filter Topology Real Polynomial

noncomputable section

variable {k : ℕ} {v : ℂ} {Γ : Fin (k+1) → ℝ → ℂ} {Q : Polynomial ℂ}

def StartsInOrder (Γ : Fin (k+1) → ℝ → ℂ) (v : ℂ) : Prop :=
  ∃ b : ℝ, ∀ i, Tendsto (fun s => unitDirection (Γ i s-v)) (𝓝[>] 0)
    (𝓝 (phase (b+i.val*(2*π/((k:ℝ)+1)))))

theorem phase_frame (i : Fin (k+1)) :
    phase (i.val*(2*π/((k:ℝ)+1))) = frameStep k ^ i.val := by
  rw [frameStep,← Complex.exp_nat_mul,phase,argument]
  congr 1
  push_cast
  ring

theorem initial_frame (hγ : ∀ i, IsShortestRay k Q v (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hq : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hv : Q.eval v ≠ 0)
    (hs : StartsInOrder Γ v) :
    ∃ a ≠ 0, ∀ i, Tendsto (fun s => (Γ (i+1) s-v)/(departureScale k s:ℂ))
      (𝓝[>] 0) (𝓝 (frames k a i)) := by
  choose c hn hc hl using fun i => (hγ i).departure_coefficient hk hd hq hm hv
  obtain ⟨b,hb⟩ := hs
  have hu (i : Fin (k+1)) : unitDirection (c i) = phase b * (frameStep k)^i.val := by
    have hd' := ((hγ i).direction_limits hk hd hq hm hv (hn i) (hl i)).1
    rw [← phase_frame i,← phase_add]
    exact tendsto_nhds_unique hd' (hb i)
  have he (i : Fin (k+1)) : c i = frames k (c 0) i := by
    refine unitDirection_inj (k := k) (hn i) ?_ ?_
    · rw [frames,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,frame_order,one_pow,mul_one,
        hc,hc]
    have ht : ‖frameStep k‖ = 1 := phase_one (2*argument k)
    have ha : unitDirection (c 0) = phase b := by simpa [frames] using hu 0
    rw [hu,frames,← ha,unitDirection,unitDirection,norm_mul,norm_pow,ht,one_pow,mul_one,
      div_mul_eq_mul_div]
  refine ⟨c 0*frameStep k,mul_ne_zero (hn _) (Complex.exp_ne_zero _),?_⟩
  intro i
  have hi : frames k (c 0*frameStep k) i = c (i+1) := by
    rw [he (i+1),frames_step,frames,frames]
    ring
  rw [hi]
  exact hl _

end
end HeunSpectralTrees.Finite.High
