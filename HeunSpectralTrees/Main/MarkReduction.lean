module

public import HeunSpectralTrees.Main.MarkSplit

/-! # From simple full ties to arbitrary regular configurations -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {X : Fin (k+1) → ℂ} {w : ℂ} {p : Marked k}

def StrictFullRatios (k : ℕ) : Prop :=
  ∀ X : Fin (k+1) → ℂ, divisorProduct X ≠ 0 →
    Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 →
      ∀ w ∈ periodSet (X,(0:ℂ)), w.im < 0

theorem simple_transfer (hk : 2 ≤ k) (hf : StrictFullRatios k)
    (hx : divisorProduct X ≠ 0) (hw : w ∈ periodSet (X,(0:ℂ))) : w.im < 0 := by
  by_contra! h
  obtain ⟨N,Y,r,hr⟩ := attained_peak hk (show badMark X w from ⟨hx,hw,h⟩)
  exact (hf Y hr.1.1 (hr.full hk) r hr.1.2.1).not_ge hr.1.2.2

theorem strict_on_disk {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hh : ∀ᶠ z in 𝓝[≠] 0, (f z).im < 0) : (f 0).im < 0 := by
  have h₀ : (f 0).im ≤ 0 := le_of_tendsto
    ((continuous_im.continuousAt.tendsto.comp hf.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds) (hh.mono fun _ h => h.le)
  by_contra! hh₀
  have he := h₀.antisymm hh₀
  have hmax : ∀ᶠ z in 𝓝 0, (f z).im ≤ (f 0).im := by
    rw [he]
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with z hz
    by_cases e : z = 0
    · exact e.symm ▸ h₀
    · exact (hz e).le
  obtain ⟨z,hz,hz'⟩ := (hh.and ((constant_im_of_localMax hf hmax).filter_mono
    nhdsWithin_le_nhds)).exists
  exact hz.ne (hz'.trans he)

theorem origin_transfer (hk : 2 ≤ k) (hf : StrictFullRatios k)
    (hr : RegularMark (X,(0:ℂ))) (hw : w ∈ periodSet (X,(0:ℂ))) : w.im < 0 := by
  have hk' : 0 < k := by omega
  have : Finite {γ // RayAt (X,(0:ℂ)) γ} := (shortestRay_count hk' (natDegree_rootPolynomial X)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  let := Fintype.ofFinite {γ // RayAt (X,(0:ℂ)) γ}
  obtain ⟨F,h⟩ := branches hk' hr
  obtain ⟨R,ha,h₀,hh⟩ := h.period_germ hk hr hw
  obtain ⟨f,hf₀,hfa,he,hd⟩ := split_path hk' hr h
  let g := fun z => (f z,(0:ℂ))
  have hg : AnalyticAt ℂ g 0 := hfa.prod analyticAt_const
  have hga : g 0 = (X,(0:ℂ)) := Prod.ext hf₀ rfl
  have hR : AnalyticAt ℂ (R ∘ g) 0 := (show AnalyticAt ℂ R (g 0) by rwa [hga]).comp hg
  have ht := hg.continuousAt.tendsto
  rw [hga] at ht
  suffices hs : ((R ∘ g) 0).im < 0 by rwa [Function.comp_apply,hga,h₀] at hs
  apply strict_on_disk hR
  filter_upwards [hd,he.filter_mono nhdsWithin_le_nhds,
    (ht.eventually hh).filter_mono nhdsWithin_le_nhds] with z hz he' hh'
  exact simple_transfer hk hf hz (hh' he').1

theorem ratio_transfer (hk : 2 ≤ k) (hf : StrictFullRatios k)
    (hr : RegularMark p) (hw : w ∈ periodSet p) : w.im < 0 := by
  let X := fun i => -p.2+p.1 i
  have he : similar (-p.2) 1 p = (X,0) := by
    apply Prod.ext
    · funext i
      simp [similar,X]
    · simp [similar]
  have hm := similar_multiplicity hr.1 one_ne_zero (-p.2)
  have hq := similar_eval (-p.2) 1 p.2 p
  rw [he] at hm
  rw [he,one_mul,neg_add_cancel,one_pow,one_mul] at hq
  have hs := similar_periods (by omega) hr one_ne_zero (-p.2) hw
  rw [he] at hs
  exact origin_transfer hk hf ⟨hm,hq.symm ▸ hr.2⟩ hs

end HeunSpectralTrees.Transfer
