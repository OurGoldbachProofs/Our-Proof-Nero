import Q484.Compression.Selection
import Q484.Compression.GridCompression

noncomputable section
namespace Q484.Compression
open scoped Classical
variable {ι J L S E : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {N d m : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
    (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1800000 in
theorem grid_chain
    (base : J → Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : J → ((ι → ℤ) →+ ℂ))
    (sep : ∀ j, ∀ φ : AddChar H ℂ, Function.Injective (fun k : Fin m =>
      z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)))
    (δ : L → J → ι → ℤ) (c : L → J → ℂ)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (J → H × Fin m) ℂ) (input : Matrix (J → H × Fin m) E ℂ) :
    let Y := Fin (tileRows d (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ
    let B := fun l j => truncatedProductMatrix (m := m)
      (fun t k => c l j * gridLabel H (δ l j) t * z j (δ l j) ^ k.val / (k.val.factorial : ℂ))
    let diag := fun l j (y : Y) => c l j * y.2 (-(signedFaceShift (fun i => N * q i) (δ l j)))
    let r := fun l j => (paddedExceptions (fun i => N * q i) (δ l j) (tileRows d (∏ i, q i))).card
    let cost := fun l => ∑ j, r l j * ∏ _k ∈ Finset.univ.erase j, Fintype.card Y
    let original := fun s => station (fun l => piMatrix (X := fun _ : J => H × Fin m)
      (Y := fun _ => H × Fin m) (B l)) (terms s)
    let main := fun s => station
      (fun l => Matrix.diagonal (fun y : J → Y => ∏ j, diag l j (y j))) (terms s)
    ∃ left : Matrix E (J → Y) ℂ, ∃ right : Matrix (J → Y) E ℂ,
    ∃ correction : S → Matrix (J → Y) (J → Y) ℂ,
    (∀ s, (correction s).rank ≤
      ((terms s).map fun t => if t.2.isEmpty then
        Fintype.card (J → Y) - Fintype.card (J → H × Fin m) else 0).sum +
      ((terms s).map fun t => (t.2.map cost).sum).sum) ∧
    ∀ w : List S, left * (w.map fun s => main s + correction s).prod * right =
      out * (w.map original).prod * input := by
  intro Y B diag r cost original main
  refine select_chain (X := fun _ : J => H × Fin m) (Y := fun _ => Y)
    B diag r ?_ terms out input
  intro j
  obtain ⟨i,p,hp,h⟩ := grid_compression H q hq hsize hm (base j) (z j) (sep j)
  exact ⟨i,p,hp,fun l => h (δ l j) (c l j)⟩

end Q484.Compression
