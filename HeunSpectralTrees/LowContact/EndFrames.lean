module
public import HeunSpectralTrees.LowContact.Frames
import Mathlib.Tactic.Linarith

/-! # Applying the endpoint charts on both arcs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


variable {ι : Type*} {L : Filter ι} {k : ℕ} {D : ι → ℂ} {Q G : ι → ℂ → ℂ}
  {A B : ι → Arc} {a : Arc} {V : Set ℂ} {x : ℝ} {p v : ℂ}

theorem base_charts (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ unit) (hc : ContinuousOn a.z unit) (ho : IsOpen V) (hz : a.z x ∈ V)
    (hh : ∀ᶠ i in L, ∃ d, Handles k (Q i) (D i) (V ×ˢ univ) d) :
    LocalCharts k L Q D A B a x := by
  obtain ⟨d,hd⟩ := patches L (fun i d => Handles k (Q i) (D i) (V ×ˢ univ) d) hh
  refine ⟨_,d,ho.prod isOpen_univ,hd,?_,?_⟩
  · exact ((hc _ hx).eventually (ho.mem_nhds hz)).mono fun _ h => ⟨h,trivial⟩
  filter_upwards [(hA.path _ hx).eventually (ho.mem_nhds hz),
    (hB.path _ hx).eventually (ho.mem_nhds hz)] with t h h' using ⟨⟨h,trivial⟩,⟨h',trivial⟩⟩

theorem start_charts (hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hc : ContinuousOn a.z unit) (he : a.z 0=0) (hd : Tendsto D L (𝓝 p))
    (hp : p ≠ 0) (hv : v ≠ 0) (hg : BaseNear L G 0 v) (heq : ∀ i z, Q i z=z*G i z) :
    LocalCharts k L Q D A B a 0 := by
  obtain ⟨Z,ho,hz,h⟩ := frames hk hv hp.symm tendsto_const_nhds hd hg
  refine base_charts hA hB ⟨le_rfl,zero_le_one⟩ hc ho (by rw [he];exact hz) ?_
  filter_upwards [h] with i hi
  obtain ⟨f⟩ := hi
  refine ⟨zeroPatch hk f.parametrized,?_⟩
  rintro z y ⟨hz,_⟩ hn
  have hu := f.subset hz
  have hw : (y/f.H z)^k=z := by
    rcases hn with ⟨hy,hz'⟩|⟨_,hy⟩
    · rw [hy,zero_div,zero_pow hk,hz'.resolve_right (f.excludes _ hz)]
    rw [div_pow,hy,heq,← f.lifts _ hu,mul_div_cancel_right₀ _ (pow_ne_zero k
      (f.parametrized.smooth _ hu).2)]
  exact ⟨hu,f.admitCoord z hz _ (by rw [hw,sub_zero]),hw⟩

theorem finish_charts (hk : 2 ≤ k) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hc : ContinuousOn a.z unit) (he : a.z 1=p) (hd : Tendsto D L (𝓝 p))
    (hp : p ≠ 0) (hv : v ≠ 0) (hg : BaseNear L G p v) (heq : ∀ i z, Q i z=G i z/(z-D i)) :
    LocalCharts k L Q D A B a 1 := by
  have hn : k ≠ 0 := by omega
  obtain ⟨Z,ho,hz,h⟩ := frames hn hv hp hd tendsto_const_nhds hg
  refine base_charts hA hB ⟨zero_le_one,le_rfl⟩ hc ho (by rw [he];exact hz) ?_
  filter_upwards [h] with i hi
  obtain ⟨f⟩ := hi
  refine ⟨polePatch hk f.parametrized,?_⟩
  rintro z y ⟨hz,_⟩ hn'
  have hu := f.subset hz
  have hw : (f.H z/y)^k=z-D i := by
    rcases hn' with ⟨hy,hz'⟩|⟨_,hy⟩
    · rw [hy,div_zero,zero_pow hn,hz'.resolve_left (f.excludes _ hz),sub_self]
    rw [div_pow,hy,heq,← f.lifts _ hu,div_div_cancel₀ (pow_ne_zero k
      (f.parametrized.smooth _ hu).2)]
  exact ⟨hu,f.admitCoord z hz _ hw,hw⟩

end HeunSpectralTrees.LowContact.Motion
