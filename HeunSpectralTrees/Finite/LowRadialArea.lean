module

public import HeunSpectralTrees.Finite.LowClosedArea
public import HeunSpectralTrees.LowRadial.Dominance
public import HeunSpectralTrees.LowRadial.Ends
public import HeunSpectralTrees.LowRadial.ShoreMatch

@[expose] public section

/-! # Closed area and the angular theorem for the actual radial periods -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem eta_sector (hk : 1 < k) (hQ : Good Q) (m : Fin (k+1)) :
    SectorData (eta Q m) (lo Q m) (hi Q m) :=
  ⟨eta_integrable hk hQ m,eta_bound hk hQ m,eta_ae_continuous hQ m,
    fun _ h => eta_regular hQ h,eta_top hk Q m,eta_bot hk Q m⟩

theorem radial_area (hk : k = 3 ∨ k = 4) (Q : Fin (k+1) → ℂ) (hQ : Good Q) :
    (List.ofFn (periods Q)).sum = 0 ∧
      radialEnergy Q = Real.sin (angle k)*area k (List.ofFn (periods Q)) ∧
      0 < radialEnergy Q := by
  have hk' : 1 < k := by omega
  obtain ⟨hc,he⟩ := radial_energy_eq hk hQ (eta_sector hk' hQ)
    (fun _ _ h => before_tip hk' hQ h) (fun _ _ h => after_tip hk' h)
    (integral_to_tip hk' Q)
  exact ⟨hc,he,radial_energy_pos hQ (eta_sector hk' hQ)⟩

theorem radial_closed (hk : k = 3 ∨ k = 4) (Q : Fin (k+1) → ℂ) (hQ : Good Q) :
    ClosedArea (periods Q) := by
  obtain ⟨hc,he,hp⟩ := radial_area hk Q hQ
  rw [he] at hp
  exact ⟨hc,pos_of_mul_pos_right hp (sin_pos hk).le⟩

theorem radial_sign (hk : k = 3 ∨ k = 4) (hQ : Good Q) : Clockwise (periods Q) :=
  radial_clockwise hk (radial_closed hk) Q hQ

theorem exchange_sign (hk : k = 4) (hQ : Good Q) (f : Bool) (i : Fin (k+1)) :
    Clockwise (moveAt f i (periods Q)) :=
  exchange_clockwise hk (radial_closed (.inr hk)) Q hQ f i

end
end HeunSpectralTrees.Finite.Low
