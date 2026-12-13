import SymCapture
open Filter Topology
open scoped Classical
namespace SymPrime

theorem harmonic_local {R : Set ℕ} {L : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    {ω : Ω} {σ B : ℝ} (h : ¬ bad R (-σ) B ω) :
    localEvent {k | B < harmonic R L k σ} ω := by
  unfold bad at h
  push Not at h
  obtain ⟨m,hm⟩ := h
  let F := (Finset.Icc 1 m).filter (fun i => i ∈ R ∧ 0 < -σ * (ω (i:ℤ) + ω (-(i:ℤ))))
  have all : ∀ i : F, localEvent {k | radius R L k σ i} ω := by
    intro i
    obtain ⟨hm',hR,hd⟩ := Finset.mem_filter.mp i.property
    exact capture hl (Finset.mem_Icc.mp hm').1 hR hd
  apply (localEvent.all (s := fun i : F => {k | radius R L k σ i}) all).mono
  intro k hk
  change B < harmonic R L k σ
  apply lt_of_lt_of_le hm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have r : radius R L k σ i := hk ⟨i,hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.2.2.1,r⟩
  · intros; positivity

theorem both_local {R : Set ℕ} {L : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    (B : ℝ) {ω : Ω} (h : bothSigns R ω) :
    localEvent {k | B < harmonic R L k 1 ∧ B < harmonic R L k (-1)} ω := by
  obtain ⟨U,hu,gu⟩ := harmonic_local hl (σ := 1) (h B).2
  obtain ⟨V,hv,gv⟩ := harmonic_local hl (σ := -1) (B:=B) (R:=R) (ω:=ω)
    (by rw [neg_neg]; exact (h B).1)
  refine ⟨U ∩ V,inter_mem hu hv,?_⟩
  filter_upwards [gu,gv] with n u v
  exact fun k hk y => ⟨u _ hk y.1,v _ hk y.2⟩
#print axioms both_local
end SymPrime
