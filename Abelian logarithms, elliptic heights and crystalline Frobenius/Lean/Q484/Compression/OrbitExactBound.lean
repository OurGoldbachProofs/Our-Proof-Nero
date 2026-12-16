import Q484.Compression.OrbitRectBound
import Q484.Compression.OrbitGridBound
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
theorem orbit_exact_bound {Z : Type*} [Fintype Z] [DecidableEq Z]
    (base : J → Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : J → ((ι → ℤ) →+ ℂ))
    (L₀ ε : ℝ) (hL : 1 ≤ L₀) (hε : 0 < ε)
    (hbnd : ∀ j, ∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)‖ ≤ L₀)
    (hgap : ∀ j, ∀ φ : AddChar H ℂ, ∀ a b : Fin m, a ≠ b →
      ε ≤ ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,b)).val) -
        z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,a)).val)‖)
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (e : Z ≃ ((J → H × Fin m) × P))
    (C : Matrix X Z ℂ) (R : Matrix Z X ℂ) (hrc : R * C = 1) (hcr : C * R = 1)
    (a₁ b₁ : ℝ) (hc : ∀ x y, ‖C x y‖ ≤ a₁) (hr : ∀ x y, ‖R x y‖ ≤ b₁)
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
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        ((∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * b₁)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        (a₁ * ∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List L, (i * (w.map fun l => C * V l * R).prod * p -
        repeatedBlock (J → I) (Matrix.blockDiagonal
          (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map cost).sum := by
  intro I A v r cost M Y
  obtain ⟨U,W,hwu,hu₀,hw₀,hu⟩ := orbit_change_rect_bound e C R hrc hcr a₁ b₁ hc hr
  obtain ⟨i,p,hp,hi,hp₀,hw⟩ := orbit_grid_bound H q hq hsize hm base z L₀ ε hL hε hbnd hgap δ c indices Q U W hwu a₁ b₁ hu₀ hw₀
    (fun l => C * V l * R)
  refine ⟨i,p,hp,hi,hp₀,fun w => ?_⟩
  have h := hw w
  simp only [hu, hV, zero_add] at h
  exact h

end Q484.Compression

