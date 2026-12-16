import Q484.Local.ReceivingShiftCount

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Main Q484.Readout
open Filter Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local

theorem scaledBadCount {a d c M q : ℕ} (hd : 0 < d)
    (h : a * d ≤ c * M) (hq : c * q ≤ d) : a * q ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    a * q * d = a * d * q := by ring
    _ ≤ c * M * q := Nat.mul_le_mul_right _ h
    _ = M * (c * q) := by ring
    _ ≤ M * d := Nat.mul_le_mul_left _ hq

set_option maxHeartbeats 2500000 in
theorem receivingFraction {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (k : ℕ) (m : ℕ → ℕ) (F : ℕ → IntermediateField K Ω)
    (R : ∀ r, fieldRows E.total (F r))
    (lab : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (F r))
    (rows : receivingRows E e v Z Y B k m F R lab) :
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)], ∀ τ : F r →ₐ[K] L,
      ∀ d q : ℕ, d * (n+1) * 2 * C * q ≤ (m r ^ k)^2 →
      ∀ x : Fin d → FullGrid (Fin n) (m r ^ k),
      (univ.filter fun a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k) =>
        ¬ receivingGood E Z Y B (R r) (lab r) τ (e ((((m r ^ k : ℕ) : L))⁻¹ • v))
          (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a)).card * q ≤
        Fintype.card (Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k)) := by
  obtain ⟨C,h⟩ := receivingRows_tests E Z Y B e v k m F R lab rows
  refine ⟨C, ?_⟩
  filter_upwards [h] with r hr
  intro inst τ d q hq x
  obtain ⟨b,bad,he,hh⟩ := hr τ
  obtain ⟨hcard,hcover⟩ := hh d x
  rw [← he]
  refine scaledBadCount (pow_pos (NeZero.pos (m r ^ k)) 2) ?_ hq
  have ht := coordinateBadCount
    (univ.filter fun a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k) =>
      ¬ receivingGood E Z Y B (R r) (lab r) τ
        (receivingPoints E τ (R r) - receivingPoints E τ (lab r b))
        (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a))
    (receivingSmallSets bad x) hcard (fun a ha => hcover a (mem_filter.mp ha).2)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, mul_assoc] using ht

end Q484.Local
