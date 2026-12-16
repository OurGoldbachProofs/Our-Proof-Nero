import Q484.Readout.StationShift

namespace Q484.Smooth
open Q484.Arch Q484.Readout

theorem stationJet {R Y I T K : Type*} [Fintype R] [DecidableEq R]
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    [DecidableEq T] [Fintype T] [Field K] {N d J : ℕ} [NeZero N]
    (u : R → ℤ) (C : Matrix I (Y × (R → Fin N)) ℂ)
    (D : Matrix (Y × (R → Fin N)) I ℂ) (hcd : C * D = 1)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (bad : Finset T) (τ : K →+* ℂ) (a : T → (Fin d → ℕ) → K)
    (b : T → (Fin d → ℕ) → ℂ) (f : T → (Fin d → ℂ) → ℂ)
    {B ε r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (hp : ∀ i j, ‖(C * blockShiftLetter N Y u * D) i j‖ ≤ B)
    (h : ∀ i (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      C i (registerPerm N Y u x) = (shiftedJet S e p b * C) i x)
    (hs : ∀ i ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => (τ (a i k) - b i k) * (r : ℂ) ^ (∑ l, k l) *
        ∏ l, v l ^ k l) (f i v))
    (hf : ∀ i ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ‖f i v‖ ≤ ε) :
    let P := C * blockShiftLetter N Y u * D
    ∃ L E : Matrix I I ℂ, (shiftedJet S e p a).map τ = P + L + E ∧
      L.rank ≤ bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card ∧
      (∀ i j, ‖E i j‖ ≤ ε / r ^ J) ∧ ∀ i j, ‖P i j + E i j‖ ≤ B + ε / r ^ J := by
  intro P
  obtain ⟨M,he,hm⟩ := register_shift_boundary u C D hcd S e p b h
  let B₀ := ∑ i, ∑ j, ‖shiftedJet S e p b i j‖
  have hsup (i j : I) : ‖shiftedJet S e p b i j‖ ≤ B₀ :=
    (Finset.single_le_sum (f := fun j => ‖shiftedJet S e p b i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖shiftedJet S e p b i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  obtain ⟨L,E,hl,hrk,hE,_⟩ :=
    shiftedJet_decomposition S hj e p bad τ a b f hr hr' hε hsup hs hf
  refine ⟨L + -M,E,?_,?_,hE,fun i j =>
    (norm_add_le _ _).trans (add_le_add (hp i j) (hE i j))⟩
  · unfold P
    rw [he,hl]
    abel
  · have hneg : (-M).rank ≤ M.rank := by
      simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) M
    exact (Q484.Tensor.rankSumBound L (-M)).trans (Nat.add_le_add hrk (hneg.trans hm))

end Q484.Smooth

