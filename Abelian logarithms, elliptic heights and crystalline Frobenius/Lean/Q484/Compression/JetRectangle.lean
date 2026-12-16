import Q484.Compression.GridCompression
import Q484.Compression.JetGrid

noncomputable section
namespace Q484.Compression
open scoped Classical Kronecker
open Q484.Tensor

variable {ι J L S W P η : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P]
    {N d m : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
    (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1000000 in
theorem jet_rectangle
    (base : J → Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : J → ((ι → ℤ) →+ ℂ))
    (sep : ∀ j, ∀ φ : AddChar H ℂ, Function.Injective (fun k : Fin m =>
      z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)))
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (T : L → Matrix ((J → H × Fin m) × P) ((J → H × Fin m) × P) ℂ)
    (terms : S → List (ℂ × List L))
    (R : S → Matrix ((J → H × Fin m) × P) ((J → H × Fin m) × P) ℂ)
    (out : Matrix W ((J → H × Fin m) × P) ℂ)
    (input : Matrix ((J → H × Fin m) × P) W ℂ) :
    let I := Fin (tileRows d (∏ i, q i))
    let A := AddChar (faceBox (fun i => N * q i)) ℂ
    let B := fun l k j => truncatedProductMatrix (m := m)
      (fun t a => c l k j * gridLabel H (δ l k j) t * z j (δ l k j)^a.val / (a.val.factorial : ℂ))
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift (fun i => N * q i) (δ l k j)))
    let r := fun l k j => (paddedExceptions (fun i => N * q i) (δ l k j) (tileRows d (∏ i, q i))).card
    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l, (∏ j, v l k j (a j)) • Q l k) (terms s)))
    let Y := (P × (J → A)) × (J → I)
    ∃ left : Matrix W Y ℂ, ∃ right : Matrix Y W ℂ, ∃ D : S → Matrix Y Y ℂ,
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card Y - Fintype.card ((J → H × Fin m) × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, left * (w.map fun s => main s + D s).prod * right =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro I A B v r cost main Y
  choose i p hp hb using fun j => grid_compression H q hq hsize hm (base j) (z j) (sep j)
  obtain ⟨D,hr,hw⟩ := jet_grid i p hp T indices B v Q r
    (fun l k j => hb j (δ l k j) (c l k j)) terms R out input
  exact ⟨_,_,D,hr,hw⟩

end Q484.Compression
