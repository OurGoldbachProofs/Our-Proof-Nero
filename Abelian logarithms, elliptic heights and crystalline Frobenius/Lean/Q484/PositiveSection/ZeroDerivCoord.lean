import Q484.PositiveSection.ZeroDeriv
import Q484.PositiveSection.ZeroJetStep
import Q484.Local.WeightedLetterIdentity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth
open Q484.Local MvPolynomial
set_option maxHeartbeats 2100000

theorem zeroDerivUnit {I L : Type} [Fintype I] [Field L] [CharZero L] {d : ℕ}
    (W : Fin d → I → MvPolynomial I L) (z : I → L) (i : Fin d) (j : I)
    (hW : ∀ t, W t j = if t = i then 1 else 0) :
    algebraicJet (fun t => zeroWordD W t) (aeval z) (X j) = affineJet (z j) i := by
  have hD (t : Fin d) : zeroWordD W t (X j) =
      algebraMap L (MvPolynomial I L) (if t = i then 1 else 0) := by
    rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one, hW]
    · split <;> simp
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · simp
  funext k
  by_cases hk : k = 0
  · subst k
    rw [zeroJetOrigin (zeroWordD W) (aeval z), aeval_X]
    simp [affineJet]
  have hn : (∑ t, k t) ≠ 0 := by
    intro h
    apply hk
    funext t
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq h)
  apply mul_left_cancel₀ (show ((∑ t, k t : ℕ) : L) ≠ 0 by exact_mod_cast hn)
  rw [zeroJetStep (zeroWordD W) (aeval z), Finset.sum_eq_single i]
  · rw [hD, zeroJetConst (zeroWordD W) (aeval z)]
    by_cases he : k = Pi.single i 1
    · have hs : (∑ t, k t) = 1 := by rw [he]; simp [Pi.single_apply]
      rw [hs, Nat.cast_one, one_mul, affineJet, if_neg hk, if_pos he, he]
      simp
    · simp only [affineJet, hk, he, ↓reduceIte, mul_zero]
      split
      · rename_i h
        have ht : k - Pi.single i 1 ≠ 0 := fun hz =>
          he (le_antisymm (tsub_eq_zero_iff_le.mp hz) h)
        simp [ht]
      · rfl
  · intro b _ hb
    simp only [hD, zeroJetConst (zeroWordD W) (aeval z), hb, ↓reduceIte, ite_self]
  · simp

theorem zeroDerivCoord {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N d : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)) (x : FullGrid (Fin n) N)
    (hx : chartKeep C Q label x)
    (W : Fin d → Unit ⊕ (Option (Fin n) × ρ) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L)
    (z : Unit ⊕ (Option (Fin n) × ρ) → L)
    (hW : ∀ t, W t (.inl ()) = if t = i then 1 else 0)
    (hz : z (.inl ()) = (x.1.val : L) / N)
    (hρ : ∀ j : Option (Fin n) × ρ, algebraicJet (fun t => zeroWordD W t) (aeval z)
      (X (.inr j)) = inflateJet (e j.1) (sectionJet C D (gridBlock Q label x j.1)
        (hx j.1) (C.coord j.2))) :
    ∀ j, algebraicJet (fun t => zeroWordD W t) (aeval z) (X j) =
      letterCoordinates C Q label i e D x j := by
  intro j
  rw [letterCoordinates, dif_pos hx]
  rcases j with ⟨⟩ | j
  · rw [zeroDerivUnit W z i _ hW, hz]
    rfl
  · exact hρ j

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroDerivCoord
