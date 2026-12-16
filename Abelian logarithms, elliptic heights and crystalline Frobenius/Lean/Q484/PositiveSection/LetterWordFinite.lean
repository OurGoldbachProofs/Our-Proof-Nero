import Q484.MovingCompare.WordSize

namespace Q484.PositiveSection
open Q484.MovingCompare Q484.Smooth

private theorem liftLetterList {Ξ : Type} (s : Finset Ξ) (l : List Ξ)
    (h : ∀ z ∈ l, z ∈ s) : ∃ v : List ↥s, v.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨v, hv⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨⟨a, h a (by simp)⟩ :: v, by simp [hv]⟩

theorem letterWordFinite {Ξ X K : Type} [Fintype X] [DecidableEq X]
    [Field K] [NumberField K] (A : Ξ → Matrix X X K) {k : ℕ} {W : ℝ}
    (h : ∀ (s : Finset Ξ) {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List ↥s),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x (fun z : ↥s => A z.val) digits W ((2:ℝ)^W))) :
    ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x A digits W ((2:ℝ)^W)) := by
  classical
  intro n l x digits hlen
  let radius := fun t : Fin (n*l) × Bool => (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
  let s := Finset.univ.biUnion fun t : Fin (n*l) × Bool =>
    (Finset.Icc (-(radius t)) (radius t)).biUnion fun y => (digits t y).toFinset
  have hlift (t : Fin (n*l) × Bool) (y : ℤ) :
      ∃ v : List ↥s, v.length ≤ k * (3 * 2^k) ∧
        (|y| ≤ radius t → v.map Subtype.val = digits t y) := by
    by_cases hy : |y| ≤ radius t
    · obtain ⟨v,hv⟩ := liftLetterList s (digits t y) (fun z hz =>
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨y, Finset.mem_Icc.mpr (abs_le.mp hy),
            List.mem_toFinset.mpr hz⟩⟩)
      refine ⟨v, ?_, fun _ => hv⟩
      simpa only [← hv, List.length_map] using hlen t y
    · exact ⟨[], Nat.zero_le _, fun hy' => (hy hy').elim⟩
  choose v hv he using hlift
  obtain ⟨w⟩ := h s (n := n) (l := l) x v hv
  refine ⟨⟨w.J, w.hJ, w.length, w.size, w.hsize, ?_, ?_, ?_, w.hB, w.hJlog⟩⟩
  · intro t y hy
    rw [← he t y hy, List.length_map]
    exact w.hlen t y hy
  · intro t y hy z hz
    rw [← he t y hy] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact w.hden t y hy a ha
  · intro t y hy z hz
    rw [← he t y hy] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact w.hall t y hy a ha

end Q484.PositiveSection
