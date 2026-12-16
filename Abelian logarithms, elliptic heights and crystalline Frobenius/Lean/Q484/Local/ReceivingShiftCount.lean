import Q484.Local.ReceivingTests

namespace Q484.Local
open Q484.Division Q484.Readout Finset
open scoped Classical Fin.CommRing

theorem coordinateBadCount {I T : Type} [Fintype I] [Fintype T] [AddCommGroup T]
    (bad : Finset (I → T)) (sets : I → Finset T) {m b : ℕ}
    (count : ∀ j, (sets j).card * m ≤ b * Nat.card T)
    (cover : ∀ a ∈ bad, ∃ j, a j ∈ sets j) :
    bad.card * m ≤ Fintype.card I * b * Nat.card (I → T) := by
  let B := fun j => univ.filter (fun a : I → T => a j ∈ sets j)
  have bound (j : I) : (B j).card * m ≤ b * Nat.card (I → T) := by
    let f : (↥(B j) × T) → (↥(sets j) × (I → T)) := fun p =>
      (⟨p.1.val j, (mem_filter.mp p.1.property).2⟩, fun i => p.1.val i + p.2)
    have hi : Function.Injective f := by
      rintro ⟨a,t⟩ ⟨a',t'⟩ h
      have h₁ : a.val j = a'.val j := congrArg (fun p => p.1.val) h
      have h₂ : (fun i => a.val i + t) = (fun i => a'.val i + t') := congrArg Prod.snd h
      have ht := congrFun h₂ j
      change a.val j + t = a'.val j + t' at ht
      rw [h₁] at ht
      have eq := add_left_cancel ht
      subst t'
      exact Prod.ext (Subtype.ext (funext fun i => add_right_cancel (congrFun h₂ i))) rfl
    have hcard := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_prod, Fintype.card_coe] at hcard
    rw [Nat.card_eq_fintype_card]
    have hc := count j
    rw [Nat.card_eq_fintype_card] at hc
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := T))
    calc
      _ = ((B j).card * Fintype.card T) * m := by ring
      _ ≤ ((sets j).card * Fintype.card (I → T)) * m := Nat.mul_le_mul_right _ hcard
      _ = (sets j).card * m * Fintype.card (I → T) := by ring
      _ ≤ b * Fintype.card T * Fintype.card (I → T) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have sub : bad ⊆ univ.biUnion B := by
    intro a ha
    obtain ⟨j,hj⟩ := cover a ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  calc
    _ ≤ (∑ j, (B j).card) * m :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ j, (B j).card * m := Finset.sum_mul _ _ _
    _ ≤ ∑ _j : I, b * Nat.card (I → T) := Finset.sum_le_sum fun j _ => bound j
    _ = _ := by simp [mul_assoc]


open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
variable {n N gridCount C : ℕ} [NeZero N]
variable {K D L : Type} [Field K] [Field D] [Algebra K D]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)
    (Q : E.ambientPoints D) (label : (Fin n → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (z : E.ambientPoints L)

set_option maxHeartbeats 2200000 in
theorem receivingShiftCount (b : Fin n → ZMod N)
    (bad : Fin N → Finset (Fin n → ZMod N))
    (hs : ∀ (j : ℕ) y, receivingPoints E σ (j • Q + label y) =
      receivingPoints E σ (label (y + j • b)) + j • z)
    (hb : ∀ j : Fin N, ∀ y ∉ bad j,
      rowBound E Z Y B (receivingPoints E σ (label y)) ∧
      rowBound E Z Y B (receivingPoints E σ (label (y + j.val • b))) ∧
      rowBound E Z Y B (receivingPoints E σ (j.val • Q + label y)))
    (x : Fin gridCount → FullGrid (Fin n) N)
    (hc : ∀ i, (bad i).card * N^2 ≤ 2*C * Nat.card (Fin n → ZMod N)) :
    (univ.filter fun a : Fin gridCount × Option (Fin n) → Fin n → ZMod N =>
      ¬ receivingGood E Z Y B Q label σ z
        (x + orderedTorsionEmbed (Fin n) N gridCount a)).card * N^2 ≤
      gridCount * (n + 1) * 2 * C *
        Nat.card (Fin gridCount × Option (Fin n) → Fin n → ZMod N) := by
  have h := coordinateBadCount
    (univ.filter fun a : Fin gridCount × Option (Fin n) → Fin n → ZMod N =>
      ¬ receivingGood E Z Y B Q label σ z
        (x + orderedTorsionEmbed (Fin n) N gridCount a))
    (receivingSmallSets bad x) (receivingSmallSets_count bad hc x)
    (fun a ha => receivingSmallSets_cover E Z Y B Q label σ z b bad hs hb x a
      (mem_filter.mp ha).2)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_assoc] using h

end Q484.Local
