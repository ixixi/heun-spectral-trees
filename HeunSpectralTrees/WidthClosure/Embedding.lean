module

public import HeunSpectralTrees.WidthClosure.MeetingLimits

/-! # Stability of the two embedded boundaries of a moving sector -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry

variable {k : ℕ} {p : Marked k} {A B : Marked k → ℝ → ℂ} {γ δ : ℝ → ℂ}

theorem embedded_single (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hγ : RayAt p γ) (ha : EmbeddedBranch p γ A) :
    ∀ᶠ q in 𝓝 p, InjOn (A q) (Ici 0) := by
  have h : ∀ᶠ q in 𝓝 p, ∀ s t : ℝ, ¬ (0 ≤ s ∧ 0 ≤ t ∧ A q s = A q t ∧ s ≠ t) := by
    refine all_time_pairs p _ ?_
    intro u hp hb
    have hh := hb.mono fun _ h => not_not.mp h
    have hs := hh.mono fun _ h => h.1
    have ht := hh.mono fun _ h => h.2.1
    have he := hh.mono fun _ h => h.2.2.1
    rcases meeting_limits hk hm hγ hγ ha ha hp hs ht he with
      ⟨a,ha₀,_,hs',ht'⟩ | ⟨_,hs',ht'⟩
    · have hi := (hp.prodMk_nhds (hs'.prodMk_nhds ht')).eventually (ha.local_inj a ha₀)
      obtain ⟨i,⟨h₁,h₂,h₃,h₄⟩,hi'⟩ := (hh.and hi).exists
      exact h₄ (hi' h₁ h₂ h₃)
    · have hi := (hp.prodMk (hs'.prodMk ht')).eventually ha.far_inj
      obtain ⟨i,⟨_,_,h₃,h₄⟩,hi'⟩ := (hh.and hi).exists
      exact h₄ (hi' h₃)
  filter_upwards [h] with q hq
  intro s hs t ht he
  exact Classical.byContradiction fun hn => hq s t ⟨hs,ht,he,hn⟩

theorem embedded_pair (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hγ : RayAt p γ) (hδ : RayAt p δ) (hne : γ ≠ δ)
    (ha : EmbeddedBranch p γ A) (hb : EmbeddedBranch p δ B)
    (h₀ : ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,(0:ℝ),(0:ℝ)),
      0 < q.2.1 → 0 < q.2.2 → A q.1 q.2.1 ≠ B q.1 q.2.2) :
    ∀ᶠ q in 𝓝 p, InjOn (A q) (Ici 0) ∧ InjOn (B q) (Ici 0) ∧
      Disjoint (A q '' Ioi 0) (B q '' Ioi 0) := by
  have h : ∀ᶠ q in 𝓝 p, ∀ s t : ℝ, ¬ (0 < s ∧ 0 < t ∧ A q s = B q t) := by
    refine all_time_pairs p _ ?_
    intro u hp hfail
    have hh := hfail.mono fun _ h => not_not.mp h
    have hs := hh.mono fun _ h => h.1.le
    have ht := hh.mono fun _ h => h.2.1.le
    have he := hh.mono fun _ h => h.2.2
    rcases meeting_limits hk hm hγ hδ ha hb hp hs ht he with
      ⟨a,ha₀,he',hs',ht'⟩ | ⟨h',_⟩
    · rcases eq_or_lt_of_le ha₀ with rfl|ha'
      · have hi := (hp.prodMk_nhds (hs'.prodMk_nhds ht')).eventually h₀
        obtain ⟨i,⟨h₁,h₂,h₃⟩,hi'⟩ := (hh.and hi).exists
        exact hi' h₁ h₂ h₃
      · exact hne (hγ.eq_of_meeting hδ hk (natDegree_rootPolynomial p.1) hm ha' ha' he')
    · exact hne h'
  filter_upwards [embedded_single hk hm hγ ha,embedded_single hk hm hδ hb,h] with q h₁ h₂ hq
  refine ⟨h₁,h₂,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact hq s t ⟨hs,ht,he.symm⟩

end HeunSpectralTrees.WidthClosure
