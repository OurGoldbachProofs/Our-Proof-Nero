import Q484.Compression.OrbitRect
import Q484.Compression.OrbitGrid
noncomputable section
namespace Q484.Compression
open scoped Classical Kronecker
open Q484.Tensor

variable {ι J L X P η : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    {N d m : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
    (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1000000 in
theorem orbit_exact {Z : Type*} [Fintype Z] [DecidableEq Z]
    (base : J → Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : J → ((ι → ℤ) →+ ℂ))
    (sep : ∀ j, ∀ φ : AddChar H ℂ, Function.Injective (fun k : Fin m =>
      z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)))
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (e : Z ≃ ((J → H × Fin m) × P))
    (C : Matrix X Z ℂ) (R : Matrix Z X ℂ) (hrc : R * C = 1) (hcr : C * R = 1)
    (V : L → Matrix Z Z ℂ)
    (hV : ∀ l, ((V l).submatrix e.symm e.symm - ∑ k ∈ indices l,
      piMatrix (fun j => truncatedProductMatrix (m := m)
        (fun t a => c l k j * gridLabel H (δ l k j) t * z j (δ l k j)^a.val / (a.val.factorial : ℂ))) ⊗ₖ
        Q l k).rank = 0) :
    let I := Fin (tileRows d (∏ i, q i))
    let A := AddChar (faceBox (fun i => N * q i)) ℂ
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift (fun i => N * q i) (δ l k j)))
    let r := fun l k j => (paddedExceptions (fun i => N * q i) (δ l k j) (tileRows d (∏ i, q i))).card
    let cost := fun l =>
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let M := fun l (a : J → A) => ∑ k ∈ indices l, (∏ j, v l k j (a j)) • Q l k
    let Y := (P × (J → A)) × (J → I)
    ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      ∀ w : List L, (i * (w.map fun l => C * V l * R).prod * p -
        repeatedBlock (J → I) (Matrix.blockDiagonal
          (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map cost).sum := by
  intro I A v r cost M Y
  obtain ⟨U,W,hwu,hu⟩ := orbit_change_rect e C R hrc hcr
  obtain ⟨i,p,hp,hw⟩ := orbit_grid H q hq hsize hm base z sep δ c indices Q U W hwu
    (fun l => C * V l * R)
  refine ⟨i,p,hp,fun w => ?_⟩
  have h := hw w
  simp only [hu, hV, zero_add] at h
  exact h

end Q484.Compression
