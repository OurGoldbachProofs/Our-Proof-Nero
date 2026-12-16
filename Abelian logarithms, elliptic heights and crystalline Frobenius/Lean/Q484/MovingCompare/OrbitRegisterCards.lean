import Q484.MovingCompare.OrbitPhysicalCoset

namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical

theorem orbit_register_cards {σ D W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype D] [Fintype W] (full : Finset σ)
    (N d₀ J k : ℕ) {w : ℕ} (q : Fin w → ℕ)
    [∀ i, NeZero (N*q i)] {H : ℕ}
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    Fintype.card A = (Nat.card D*N^w*(∏ i,q i))^full.card ∧
    Fintype.card I = tileRows d₀ (∏ i,q i)^full.card ∧
    Fintype.card Y = H ∧
    Fintype.card ((Y × A) × I) =
      (Nat.card D*N^w*(∏ i,q i))^full.card * tileRows d₀ (∏ i,q i)^full.card * H := by
  intro A I Y
  have ha : Fintype.card A = (Nat.card D*N^w*(∏ i,q i))^full.card := by
    unfold A
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,AddChar.card_eq,
      Nat.card_eq_fintype_card,← mul_pow]
    congr 1
    simp only [faceBox,Fintype.card_pi,Fintype.card_fin,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ]
    ring
  have hi : Fintype.card I = tileRows d₀ (∏ i,q i)^full.card := by
    unfold I
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  have hy : Fintype.card Y = H := by
    have h := Fintype.card_congr idx
    rw [Fintype.card_fin] at h
    rw [← h]
    unfold Y
    simp only [Fintype.card_prod]
    ring
  refine ⟨ha,hi,hy,?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,hy,ha,hi]
  ring

end Q484.MovingCompare
