import Q484.Compression.SeparatedGrid
import Q484.Compression.BoundedJet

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

include hq hsize hm in
set_option maxHeartbeats 1000000 in
theorem separated_jet_rectangle
    (axis : ι) (u : (ι → ℤ) →+ ℂ) (M : ℕ)
    (hw : ∀ i, (if i = axis then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    let s := gridFrequencySet N d q axis
    let err := fun x : ι → ℤ => (s.card : ℝ)^2 * ε *
      (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖
    ∃ z : (ι → ℤ) →+ ℂ, (∀ x, ‖z x - u x‖ ≤ err x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε / 3 ≤ ‖z x - z y‖) ∧
    ∀ C : ℝ, 1 ≤ C → (∀ x ∈ s, ‖u x‖ + err x ≤ C) →
    ∀
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (T : L → Matrix ((J → H × Fin m) × P) ((J → H × Fin m) × P) ℂ)
    (terms : S → List (ℂ × List L))
    (R : S → Matrix ((J → H × Fin m) × P) ((J → H × Fin m) × P) ℂ)
    (out : Matrix W ((J → H × Fin m) × P) ℂ)
    (input : Matrix ((J → H × Fin m) × P) W ℂ)
    (a b c₀ d₀ : ℝ),
    (∀ w x, ‖out w x‖ ≤ a) → (∀ x w, ‖input x w‖ ≤ b) →
    (∀ l x y, ‖(station T (terms l) + R l) x y‖ ≤ c₀) →
    let U := (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
      (1 * (((C+1)^(m-1) * ((ε / 3)^(m-1))⁻¹) * (m.factorial : ℝ)))
    let V := (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (C ^ m * 1)
    let n := (Fintype.card ((J → H × Fin m) × P) : ℝ)
    let I := Fin (tileRows d (∏ i, q i))
    let A := AddChar (faceBox (fun i => N * q i)) ℂ
    let B := fun l k j => truncatedProductMatrix (m := m)
      (fun t a => c l k j * gridLabel H (δ l k j) t * z (δ l k j)^a.val / (a.val.factorial : ℂ))
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift (fun i => N * q i) (δ l k j)))
    let r := fun l k j => (paddedExceptions (fun i => N * q i) (δ l k j) (tileRows d (∏ i, q i))).card
    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l, (∏ j, v l k j (a j)) • Q l k) (terms s)))
    let Y := (P × (J → A)) × (J → I)
    (∀ l x y, ‖main l x y‖ ≤ d₀) →
    ∃ left : Matrix W Y ℂ, ∃ right : Matrix Y W ℂ, ∃ D : S → Matrix Y Y ℂ,
      (∀ w y, ‖left w y‖ ≤ n * (a * ∏ _j : J, V)) ∧
      (∀ y w, ‖right y w‖ ≤ n * ((∏ _j : J, U) * b)) ∧
      (∀ l x y, ‖D l x y‖ ≤ n^2 * (∏ _j : J, U) * c₀ * (∏ _j : J, V) + d₀) ∧
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card Y - Fintype.card ((J → H × Fin m) × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, left * (w.map fun s => main s + D s).prod * right =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro s err
  obtain ⟨z,hz,hs,h⟩ := separated_grid H q hq hsize hm axis u M hw ε hε
  refine ⟨z,hz,hs,?_⟩
  intro C hC hR δ c indices Q T terms R out input a b c₀ d₀ ho hu hc U V n I A B v r cost main Y hd
  obtain ⟨i,p,hp,hi,hp',hb⟩ := h C hC hR
  have hchain := bounded_jet_grid (U := fun _ : J => U) (V := fun _ : J => V)
    (fun _ : J => i) (fun _ : J => p) (fun _ => hp) T indices B v Q r
    (fun l k j => hb (δ l k j) (c l k j)) terms R out input
    (fun _ => hi) (fun _ => hp') ho hu hc hd
  exact ⟨_,_,_,hchain⟩

end Q484.Compression
