module

public import HeunSpectralTrees.WidthClosure.Crowded

/-! # Two labels near a noncentral cylinder would lie in the same component -/

@[expose] public section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric
open scoped Classical

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {Γ : ℕ → Fin (k+1) → ℝ → ℂ} {z : ℂ}

theorem noncentral (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hr : ∀ n i, RayAt (X n,(0:ℂ)) (Γ n i))
    (hi : ∀ n, Function.Injective (Γ n)) (hz : z ≠ 0) :
    (rootPolynomial Y).rootMultiplicity z < k := by
  by_contra! hm
  obtain ⟨r,hp,h⟩ := missed_ball hk hX hY hz hm
  obtain ⟨n,hn,he⟩ := (h.and (near_roots hY hp)).exists
  have hs : ball z r ⊆ rayComplement (Γ n) := by
    rintro w hw i ⟨s,rfl⟩
    exact hn _ (hr n i) s hw
  have hw := hs (mem_ball_self hp)
  have ha := (convex_ball z r).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hp) hs
  obtain ⟨j,_,hj⟩ := unique_sector_root (hr n) (hi n) (by omega) (regular hk (hX n))
    (divisor_nonroot (hX n).1) (by simp) hw
  have hb : (Finset.univ.filter fun i => z = Y i) ⊆ ({j} : Finset (Fin (k+1))) := by
    intro i hi'
    apply Finset.mem_singleton.mpr
    apply hj
    apply ha
    rw [mem_ball,dist_eq_norm,(Finset.mem_filter.mp hi').2]
    exact he i
  rw [multiplicity_rootPolynomial] at hm
  have ht := Finset.card_le_card hb
  rw [Finset.card_singleton] at ht
  omega

end HeunSpectralTrees.WidthClosure
