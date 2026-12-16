import Q484.Local.ZeroReceiving
import Q484.Local.ReceivingFraction

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Main Q484.Readout
open Filter Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local

set_option maxHeartbeats 2500000 in
theorem dualReceivingFraction {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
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
        Fintype.card (Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k)) ∧
      (univ.filter fun a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k) =>
        ¬ receivingGood E Z Y B 0 (lab r) τ 0
          (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a)).card * q ≤
        Fintype.card (Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k)) := by
  obtain ⟨C, hc⟩ := receivingFraction E Z Y B e v k m F R lab rows
  obtain ⟨D, hd⟩ := receivingFraction E Z Y B (fun _ : Fin n → L => 0) 0
    k m F (fun _ => 0) lab (receivingRows_zero E Z Y B rows)
  refine ⟨max C D, ?_⟩
  filter_upwards [hc, hd] with r hr hs
  intro inst τ d q hq x
  constructor
  · exact hr τ d q ((Nat.mul_le_mul_right q
      (Nat.mul_le_mul_left _ (le_max_left C D))).trans hq) x
  · exact hs τ d q ((Nat.mul_le_mul_right q
      (Nat.mul_le_mul_left _ (le_max_right C D))).trans hq) x

end Q484.Local

