module

public import HeunSpectralTrees.WidthClosure.EmbeddedBranch

/-! # Limits of hypothetical collisions on continued rays -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry

variable {k : ℕ} {p : Marked k} {A B : Marked k → ℝ → ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {x : ι → Marked k} {s t : ι → ℝ}

theorem no_mixed_meeting {l : Filter ι} [l.NeBot] (ha : EmbeddedBranch p γ A)
    (hb : EmbeddedBranch p δ B) (hn : terminalCoefficient δ ≠ 0) (hp : Tendsto x l (𝓝 p))
    {a : ℝ} (ha₀ : 0 ≤ a) (hs : Tendsto s l (𝓝 a)) (ht : Tendsto t l atTop)
    (he : ∀ᶠ i in l, A (x i) (s i) = B (x i) (t i)) : False := by
  have h₁ := (ha.finite hp ha₀ hs).norm.eventually (gt_mem_nhds (lt_add_one ‖γ a‖))
  have h₂ := (hb.escape hn hp ht).eventually (eventually_gt_atTop (‖γ a‖+1))
  obtain ⟨i,hi,hj,hij⟩ := (h₁.and (h₂.and he)).exists
  change ‖A (x i) (s i)‖ < ‖γ a‖ + 1 at hi
  rw [hij] at hi
  exact hi.not_ge hj.le

theorem meeting_limits (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hγ : RayAt p γ) (hδ : RayAt p δ) (ha : EmbeddedBranch p γ A) (hb : EmbeddedBranch p δ B)
    {u : Ultrafilter ι} (hp : Tendsto x (u : Filter ι) (𝓝 p))
    (hs : ∀ᶠ i in (u : Filter ι), 0 ≤ s i) (ht : ∀ᶠ i in (u : Filter ι), 0 ≤ t i)
    (he : ∀ᶠ i in (u : Filter ι), A (x i) (s i) = B (x i) (t i)) :
    (∃ a ∈ Ici (0:ℝ), γ a = δ a ∧ Tendsto s (u : Filter ι) (𝓝 a) ∧
      Tendsto t (u : Filter ι) (𝓝 a)) ∨
    (γ = δ ∧ Tendsto s (u : Filter ι) atTop ∧ Tendsto t (u : Filter ι) atTop) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have h₁ := (hγ.terminal_limit hk hd hQ hm).1
  have h₂ := (hδ.terminal_limit hk hd hQ hm).1
  rcases time_dichotomy hs with ⟨a,ha₀,hs'⟩ | hs' <;>
    rcases time_dichotomy ht with ⟨b,hb₀,ht'⟩ | ht'
  · have he' := tendsto_nhds_unique_of_eventuallyEq (ha.finite hp ha₀ hs') (hb.finite hp hb₀ ht') he
    have hab := hγ.same_time hδ ha₀ hb₀ he'
    subst b
    exact Or.inl ⟨a,ha₀,he',hs',ht'⟩
  · exact (no_mixed_meeting ha hb h₂ hp ha₀ hs' ht' he).elim
  · exact (no_mixed_meeting hb ha h₁ hp hb₀ ht' hs' (he.mono fun _ h => h.symm)).elim
  · have hv := tendsto_nhds_unique_of_eventuallyEq (ha.direction h₁ hp hs')
      (hb.direction h₂ hp ht') (he.mono fun _ h => congrArg unitDirection h)
    exact Or.inr ⟨hγ.eq_of_terminal hδ hk hd hQ hm hv,hs',ht'⟩

end HeunSpectralTrees.WidthClosure
