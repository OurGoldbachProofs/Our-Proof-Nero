import Q484.Compression.GridCompression
import Q484.Compression.Boundary

namespace Q484.Compression

/-- The last rectangle and each direction use at most 1/L of the padded size. -/
theorem grid_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (δ : ι → ℤ) (r L : ℕ) (hn : ∀ i, 0 < n i)
    (hr : L ≤ r) (hs : ∀ i, L * (δ i).natAbs ≤ n i) :
    L * (paddedExceptions n δ r).card ≤
      (1 + Fintype.card ι) * (r * Fintype.card (faceBox n)) := by
  let C := Fintype.card (faceBox n)
  have each (i : ι) : L * ((δ i).natAbs * C / n i) ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ (hn i)
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left L (Nat.div_mul_le_self _ _)).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_comm C]
    exact Nat.mul_le_mul_right C (hs i)
  have total : L * (∑ i, ((δ i).natAbs * C / n i)) ≤ Fintype.card ι * C := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i)
  refine (Nat.mul_le_mul_left L (padded_face_count n δ r hn)).trans ?_
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm L r,
    Nat.mul_left_comm (Fintype.card ι) r]
  exact Nat.add_le_add (Nat.mul_le_mul_right C hr) (Nat.mul_le_mul_left r total)

end Q484.Compression

noncomputable section
namespace Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1200000 in
theorem grid_compression_budget
    (base : Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : (ι → ℤ) →+ ℂ)
    (sep : ∀ φ : AddChar H ℂ, Function.Injective (fun k : Fin m =>
      z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val))) :
    let Y := Fin (tileRows d (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ
    ∃ i : Matrix Y (H × Fin m) ℂ, ∃ p : Matrix (H × Fin m) Y ℂ, p * i = 1 ∧
      ∀ (δ : ι → ℤ) (c : ℂ),
      ∀ L : ℕ, L ≤ tileRows d (∏ i, q i) →
      (∀ a, L * (δ a).natAbs ≤ N * q a) →
      L * (i * truncatedProductMatrix (m := m)
        (fun t k => c * gridLabel H δ t * z δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun y : Y => c * y.2 (-(signedFaceShift (fun i => N * q i) δ)))).rank ≤
        (1 + Fintype.card ι) * Fintype.card Y := by
  intro Y
  obtain ⟨i,p,hp,h⟩ := grid_compression H q hq hsize hm base z sep
  refine ⟨i,p,hp,?_⟩
  intro δ c L hr hs
  have hc : Fintype.card Y = tileRows d (∏ i, q i) *
      Fintype.card (faceBox (fun i => N * q i)) := by
    unfold Y
    rw [Fintype.card_prod, Fintype.card_fin, AddChar.card_eq]
  rw [hc]
  exact (Nat.mul_le_mul_left L (h δ c)).trans
    (grid_boundary (fun i => N * q i) δ _ L
      (fun a => Nat.mul_pos (NeZero.pos N) (hq a)) hr hs)

end Q484.Compression
