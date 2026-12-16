import Q484.Compression.Faces
import Q484.Compression.Columns

namespace Q484.Compression

variable {ι : Type*} (n : ι → ℕ) [∀ i, NeZero (n i)] (δ : ι → ℤ)

/-- Signed translation as an element of the finite product of cyclic groups. -/
def signedFaceShift : faceBox n :=
  fun i => Fin.ofNat (n i) (δ i).toNat - Fin.ofNat (n i) (-δ i).toNat

theorem signedFaceShift_val (x : faceBox n) (i : ι) (h : ¬ crosses n δ x i) :
    (((x + signedFaceShift n δ) i).val : ℤ) = (x i).val + δ i := by
  unfold crosses at h
  let y : Fin (n i) := ⟨((x i).val + δ i).toNat, by omega⟩
  have hy : (y.val : ℤ) = (x i).val + δ i := by
    dsimp only [y]
    omega
  have he : (x + signedFaceShift n δ) i = y := by
    change x i + (Fin.ofNat (n i) (δ i).toNat - Fin.ofNat (n i) (-δ i).toNat) = y
    rw [← add_sub_assoc, sub_eq_iff_eq_add]
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add]
    change ((x i).val + (δ i).toNat % n i) % n i =
      (y.val + (-δ i).toNat % n i) % n i
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    exact congrArg (fun a : ℕ => a % n i)
      (show (x i).val + (δ i).toNat = y.val + (-δ i).toNat by omega)
  rw [he, hy]

/-- Off the charged columns, both indices are retained and the cyclic shift
agrees with ordinary integral translation in every coordinate. -/
theorem retained_interior [Fintype ι] [DecidableEq ι] {r : ℕ}
    (retained : Fin r × faceBox n → Prop)
    (cover : ∀ j : Fin r × faceBox n, j.1.val + 1 < r → retained j)
    (j : Fin r × faceBox n) (hj : j ∉ paddedExceptions n δ r) :
    retained j ∧ retained (blockTranslation (signedFaceShift n δ) j) ∧
      ∀ i, (((blockTranslation (signedFaceShift n δ) j).2 i).val : ℤ) =
        (j.2 i).val + δ i := by
  classical
  have h : ¬ (j.1.val + 1 = r ∨ ∃ i, crosses n δ j.2 i) :=
    fun hbad => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  have hrow : j.1.val + 1 < r := by
    have hn : j.1.val + 1 ≠ r := fun he => h (Or.inl he)
    have ht := j.1.isLt
    omega
  exact ⟨cover j hrow, cover _ hrow, fun i =>
    signedFaceShift_val n δ j.2 i (fun hc => h (Or.inr ⟨i, hc⟩))⟩

end Q484.Compression
