import Q484.Readout.StationShift

namespace Q484.Smooth
open Q484.Arch Q484.Readout

theorem orbitShift {R Y I T K : Type*} [Fintype R] [DecidableEq R]
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    [DecidableEq T] [Fintype T] [Field K] {N d : ℕ} [NeZero N]
    (u : R → ℤ) (C : Matrix I (Y × (R → Fin N)) ℂ)
    (D : Matrix (Y × (R → Fin N)) I ℂ) (hcd : C * D = 1)
    (S : Finset (Fin d → ℕ))
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (Z : Matrix I I K) (τ : K →+* ℂ) (cost : ℕ)
    (b : T → (Fin d → ℕ) → ℂ)
    {B ε : ℝ}
    (hp : ∀ i j, ‖(C * blockShiftLetter N Y u * D) i j‖ ≤ B)
    (h : ∀ i (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      C i (registerPerm N Y u x) = (shiftedJet S e p b * C) i x)
    (hs : ∃ L E : Matrix I I ℂ, Z.map τ = shiftedJet S e p b + L + E ∧
      L.rank ≤ cost ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let P := C * blockShiftLetter N Y u * D
    ∃ L E : Matrix I I ℂ, Z.map τ = P + L + E ∧
      L.rank ≤ cost + Fintype.card Y * (crossingRows N (-u)).card ∧
      (∀ i j, ‖P i j‖ ≤ B) ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro P
  obtain ⟨M,he,hm⟩ := register_shift_boundary u C D hcd S e p b h
  obtain ⟨L,E,hl,hrk,hE⟩ := hs
  refine ⟨L + -M,E,?_,?_,hp,hE⟩
  · unfold P
    rw [he,hl]
    abel
  · have hneg : (-M).rank ≤ M.rank := by
      simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) M
    exact (Q484.Tensor.rankSumBound L (-M)).trans (Nat.add_le_add hrk (hneg.trans hm))

end Q484.Smooth
