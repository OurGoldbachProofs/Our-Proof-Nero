import Q484.Compression.BoundedGrid
import Q484.Compression.BoundedJet
import Q484.Compression.GridCompression
import Q484.Compression.JetGrid
import Q484.Compression.OrbitWordRank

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
theorem orbit_grid_bound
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
    (U : Matrix ((J → H × Fin m) × P) X ℂ)
    (W : Matrix X ((J → H × Fin m) × P) ℂ) (hwu : W * U = 1)
    (a₁ b₁ : ℝ) (hu : ∀ y x, ‖U y x‖ ≤ b₁) (hw : ∀ x y, ‖W x y‖ ≤ a₁)
    (V : L → Matrix X X ℂ) :
    let T := fun l => U * V l * W
    let I := Fin (tileRows d (∏ i, q i))
    let A := AddChar (faceBox (fun i => N * q i)) ℂ
    let B := fun l k j => truncatedProductMatrix (m := m)
      (fun t a => c l k j * gridLabel H (δ l k j) t * z j (δ l k j)^a.val / (a.val.factorial : ℂ))
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift (fun i => N * q i) (δ l k j)))
    let r := fun l k j => (paddedExceptions (fun i => N * q i) (δ l k j) (tileRows d (∏ i, q i))).card
    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let M := fun l (a : J → A) => ∑ k ∈ indices l, (∏ j, v l k j (a j)) • Q l k
    let Y := (P × (J → A)) × (J → I)
    ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        ((∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * b₁)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        (a₁ * ∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List L, (i * (w.map V).prod * p -
        repeatedBlock (J → I) (Matrix.blockDiagonal
          (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map cost).sum := by
  intro T I A B v r cost M Y
  choose i p hp hi hp₀ hb using fun j => bounded_grid H q hq hsize hm (base j) (z j) L₀ ε hL hε (hbnd j) (hgap j)
  let E := modeTupleEquiv J I A
  let D := modeLift E (piMatrix i) P
  let F := modeReturn E (piMatrix p) P
  have hfd : F * D = 1 := mode_pair E _ _ (mode_product_pair i p hp)
  have hpair : W * F * (D * U) = 1 := by
    rw [Matrix.mul_assoc W F, ← Matrix.mul_assoc F, hfd, Matrix.one_mul, hwu]
  refine ⟨D * U,W * F,hpair,
    modeLift_input_entry E (piMatrix i) P U (piMatrix_norm_le (M := i) hi) hu,
    output_modeReturn_entry E (piMatrix p) P W hw (piMatrix_norm_le (M := p) hp₀),
    orbit_word_rank _ _ hpair V M cost ?_⟩
  intro l
  have h : D * U * V l * (W * F) = D * T l * F := by
    simp only [T,Matrix.mul_assoc]
  rw [h]
  refine (jet_mode_cost E (piMatrix i) (piMatrix p) (T l) (indices l)
    (fun k => piMatrix (B l k)) (fun k (a : J → A) => ∏ j, v l k j (a j)) (Q l)).trans ?_
  exact Nat.add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
    Nat.mul_le_mul_right _ (mode_product_rank i p (B l k) (v l k) (r l k)
      (fun j => hb j (δ l k j) (c l k j))))

end Q484.Compression

