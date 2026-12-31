module
public import HeunSpectralTrees.LowRadial.Vertex
public import HeunSpectralTrees.LowRadial.Separation
public import HeunSpectralTrees.LowRadial.Positive

/-! # Transferring the vertex signs by induction on the number of free gaps -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Real Set Filter Topology InnerProductSpace

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}
variable {f : (Fin (k+1) → ℂ) → ℝ}

theorem slide_above (hQ : Good Q) (h : i < j) (hc : ContinuousOn f {P | Good P})
    {p : ℂ} (hp : Good (slide Q i j p)) (hf : 0 < f (slide Q i j p)) :
    above (lower Q i j) (upper Q i j) (f ∘ slide Q i j) p := by
  have ht : ContinuousWithinAt (f ∘ slide Q i j) (strip (lower Q i j) (upper Q i j)) p :=
    (hc _ hp).comp (slide_cont Q i j).continuousWithinAt (fun _ hz => good_inside hQ h hz)
  exact ⟨_,half_pos hf,ht.eventually (le_mem_nhds (half_lt_self hf))⟩

def OnStrips (f : (Fin (k+1) → ℂ) → ℝ) :=
  ∀ Q, Good Q → ∀ i j, i < j → i ∈ free Q → j ∈ free Q →
    HarmonicOnNhd (f ∘ slide Q i j) (strip (lower Q i j) (upper Q i j))

theorem transfer (hc : ContinuousOn f {P | Good P})
    (hm : ∃ M : ℝ, ∀ P, Good P → M ≤ f P)
    (hh : OnStrips f) (hv : ∀ P, Good P → Vertex P → 0 < f P)
    (Q : Fin (k+1) → ℂ) (hQ : Good Q) : 0 < f Q := by
  by_cases h : Vertex Q
  · exact hv Q hQ h
  obtain ⟨i,j,hij,hi,hj⟩ := two_free hQ h
  obtain ⟨M,hM⟩ := hm
  have hb : ∀ p, edge (lower Q i j) (upper Q i j) p →
      p ∉ exceptions Q (lower Q i j) (upper Q i j) →
      above (lower Q i j) (upper Q i j) (f ∘ slide Q i j) p := by
    intro p hp hE
    have hg := good_edge hQ hij hi hj hp hE
    exact slide_above hQ hij hc hg (transfer hc ⟨M,hM⟩ hh hv _ hg)
  have h₀ := strip_positive _ (hh Q hQ i j hij hi hj)
    ⟨M,fun _ hz => hM _ (good_inside hQ hij hz)⟩ hb 0 (origin_strip hi hj)
  simpa only [Function.comp_apply,slide_zero] using h₀
termination_by (free Q).card
decreasing_by exact fewer_free hij hi hj hp

end HeunSpectralTrees.LowRadial
