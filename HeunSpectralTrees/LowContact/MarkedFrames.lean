module
public import HeunSpectralTrees.LowContact.MarkedJoin
import Mathlib.Tactic.Linarith

/-! # Local coordinates at interior crossings and on regular portions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set ℂ} {d : ι → Patch} {S : Set ℝ}

theorem regular_charts (hk : k ≠ 0) (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hx : x ∈ core) (hs : x ∉ S) (hc : ContinuousOn a.z unit) (hc' : ContinuousAt a.y x)
    (hz : a.z x ≠ 0) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x^k)) :
    LocalCharts k L Q E A B a x := by
  obtain ⟨r,hr,h⟩ := root_disk hk hy hq
  let Z := ball (a.z x) r ∩ {u | u ≠ 0}
  have hZ : IsOpen Z := isOpen_ball.inter isOpen_ne
  have hZ' : a.z x ∈ Z := ⟨mem_ball_self hr,hz⟩
  have ht := select_near hk hy (show Tendsto (fun w : ℂ => w) (𝓝 (a.y x)) (𝓝 (a.y x)) from tendsto_id)
  obtain ⟨Y,hY,hY',hy'⟩ := _root_.mem_nhds_iff.mp (show
    {w : ℂ | selectRoot k (a.y x) (w^k)=w ∧ w ≠ 0} ∈ 𝓝 (a.y x)
    from ht.and (eventually_ne_nhds hy))
  let V := Z ×ˢ Y
  have hv : V ∈ 𝓝 (a.z x,a.y x) := (hZ.prod hY').mem_nhds ⟨hZ',hy'⟩
  have hi := Ioo_subset_Icc_self hx
  have hv' : ∀ᶠ i in L, ∃ d, Handles k (Q i) (E i) V d := by
    filter_upwards [h] with i hi
    obtain ⟨H,hH⟩ := hi
    refine ⟨horizontal _ isOpen_ball (convex_ball _ _) H (fun z h => (hH z h).1),?_⟩
    rintro z y ⟨⟨hz,hz'⟩,hy⟩ he
    obtain ⟨h₁,h₂⟩ := hY hy
    obtain ⟨_,h₃⟩ := he.resolve_left fun h => h₂ h.1
    exact ⟨hz,hz',h₂,h₁.symm.trans (by rw [h₃];exact (hH z hz).2.2.2.symm)⟩
  obtain ⟨d,hd⟩ := patches L (fun i d => Handles k (Q i) (E i) V d) hv'
  exact ⟨V,d,hZ.prod hY',hd,((hc _ hi).prodMk
    hc'.continuousWithinAt).eventually hv,
    (((hA.path x hi).prodMk_nhds (hA.root x hx hs)).eventually hv).and
      (((hB.path x hi).prodMk_nhds (hB.root x hx hs)).eventually hv)⟩
theorem base_charts (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hx : x ∈ unit) (hc : ContinuousOn a.z unit) (ho : IsOpen V) (hz : a.z x ∈ V)
    (hh : ∀ᶠ i in L, ∃ d, Handles k (Q i) (E i) (V ×ˢ univ) d) :
    LocalCharts k L Q E A B a x := by
  obtain ⟨d,hd⟩ := patches L (fun i d => Handles k (Q i) (E i) (V ×ˢ univ) d) hh
  refine ⟨_,d,ho.prod isOpen_univ,hd,?_,?_⟩
  · exact ((hc _ hx).eventually (ho.mem_nhds hz)).mono fun _ h => ⟨h,trivial⟩
  filter_upwards [(hA.path _ hx).eventually (ho.mem_nhds hz),
    (hB.path _ hx).eventually (ho.mem_nhds hz)] with t h h' using ⟨⟨h,trivial⟩,⟨h',trivial⟩⟩

theorem start_charts (hk : k ≠ 0) (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hc : ContinuousOn a.z unit) (hx : x ∈ unit) (he : a.z x=0) (hd : Tendsto E L (𝓝 p))
    (hp : p ≠ 0) (hv : v ≠ 0) (hg : BaseNear L G 0 v) (heq : ∀ i z, Q i z=z*G i z) :
    LocalCharts k L Q E A B a x := by
  obtain ⟨Z,ho,hz,h⟩ := frames hk hv hp.symm tendsto_const_nhds hd hg
  refine base_charts hA hB hx hc ho (by rw [he];exact hz) ?_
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

theorem finish_charts (hk : 2 ≤ k) (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hc : ContinuousOn a.z unit) (hx : x ∈ unit) (he : a.z x=p) (hd : Tendsto E L (𝓝 p))
    (hp : p ≠ 0) (hv : v ≠ 0) (hg : BaseNear L G p v) (heq : ∀ i z, Q i z=G i z/(z-E i)) :
    LocalCharts k L Q E A B a x := by
  have hn : k ≠ 0 := by omega
  obtain ⟨Z,ho,hz,h⟩ := frames hn hv hp hd tendsto_const_nhds hg
  refine base_charts hA hB hx hc ho (by rw [he];exact hz) ?_
  filter_upwards [h] with i hi
  obtain ⟨f⟩ := hi
  refine ⟨polePatch hk f.parametrized,?_⟩
  rintro z y ⟨hz,_⟩ hn'
  have hu := f.subset hz
  have hw : (f.H z/y)^k=z-E i := by
    rcases hn' with ⟨hy,hz'⟩|⟨_,hy⟩
    · rw [hy,div_zero,zero_pow hn,hz'.resolve_left (f.excludes _ hz),sub_self]
    rw [div_pow,hy,heq,← f.lifts _ hu,div_div_cancel₀ (pow_ne_zero k
      (f.parametrized.smooth _ hu).2)]
  exact ⟨hu,f.admitCoord z hz _ hw,hw⟩


end Broken
end HeunSpectralTrees.LowContact.Motion
