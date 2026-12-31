module
public import HeunSpectralTrees.LowContact.Ramify
public import HeunSpectralTrees.LowContact.Disks
import Mathlib.Tactic.Linarith

/-! # Uniform neighborhoods for moving branch points -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


variable {ι : Type*} {L : Filter ι} {k : ℕ} {G : ι → ℂ → ℂ} {C T : ι → ℂ}
  {p v t : ℂ}

structure Frame (k : ℕ) (c t : ℂ) (G : ℂ → ℂ) (Z : Set ℂ) where
  U : Set ℂ
  H : ℂ → ℂ
  r : ℝ
  parametrized : Covers k c r U H
  lifts : ∀ z ∈ U, H z ^ k = G z
  subset : Z ⊆ U
  excludes : ∀ z ∈ Z, z ≠ t
  admitCoord : ∀ z ∈ Z, ∀ w : ℂ, w^k=z-c → w ∈ ball (0:ℂ) r

theorem frames (hk : k ≠ 0) (hv : v ≠ 0) (ht : p ≠ t) (hc : Tendsto C L (𝓝 p))
    (hT : Tendsto T L (𝓝 t)) (hg : BaseNear L G p v) :
    ∃ Z : Set ℂ, IsOpen Z ∧ p ∈ Z ∧ ∀ᶠ i in L, Nonempty (Frame k (C i) (T i) (G i) Z) := by
  have hw := select_pow hk one_ne_zero v
  have hn : selectRoot k 1 v ≠ 0 := by
    intro h
    exact hv (hw.symm.trans (by rw [h,zero_pow hk]))
  rw [← hw] at hg
  obtain ⟨s,hs,hh⟩ := root_disk hk hn hg
  have hc' : Tendsto (fun i : ι × ℂ => C i.1) (L ×ˢ 𝓝 0) (𝓝 p) := hc.comp tendsto_fst
  have h₀ : Tendsto (fun i : ι × ℂ => i.2) (L ×ˢ 𝓝 (0:ℂ)) (𝓝 0) := tendsto_snd
  have h₁ := (h₀.pow k).add hc'
  rw [zero_pow hk,zero_add] at h₁
  obtain ⟨r,hr,h⟩ := common_disk (p := 0) (P := fun i w => w^k+C i ∈ ball p s)
    (h₁.eventually (ball_mem_nhds p hs))
  have hd : Tendsto (fun i : ι × ℂ => i.2) (L ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
  have hd' := hd.sub (hc.comp tendsto_fst)
  rw [sub_self] at hd'
  have hn' := (hd.sub (hT.comp tendsto_fst)).eventually (eventually_ne_nhds (sub_ne_zero.mpr ht))
  obtain ⟨d,hd,hz⟩ := common_disk (P := fun i z =>
    z ∈ ball p s ∧ z - T i ≠ 0 ∧ z - C i ∈ ball 0 (r^k))
    ((hd.eventually (ball_mem_nhds p hs)).and (hn'.and
      (hd'.eventually (ball_mem_nhds _ (pow_pos hr _)))))
  refine ⟨ball p d,isOpen_ball,mem_ball_self hd,?_⟩
  filter_upwards [hh,h,hz] with i H hi he
  obtain ⟨f,hf⟩ := H
  refine ⟨⟨ball p s,f,r,⟨fun z hz => ⟨(hf z hz).1,(hf z hz).2.1⟩,hi⟩,
    fun z hz => (hf z hz).2.2.1,fun {z} hz => (he z hz).1,
    fun z hz => sub_ne_zero.mp (he z hz).2.1,?_⟩⟩
  intro z h₁ w e
  rw [mem_ball,dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ _ hr.le
  rw [← norm_pow,e,← dist_zero_right]
  exact (he z h₁).2.2

end HeunSpectralTrees.LowContact.Motion
