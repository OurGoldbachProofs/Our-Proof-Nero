import Q484.MovingCompare.RoundRealized

namespace Q484.MovingCompare
open scoped Classical
noncomputable section
variable {X Λ I H : Type} {A : ℕ}

/-- A label and a multiplicity coordinate, in the order used by the chain. -/
def roundReorder (e : Λ ≃ Fin A × H) : (Λ × I) ≃ RoundState A I H where
  toFun := fun x => ((e x.1).1, x.2, (e x.1).2)
  invFun := fun x => (e.symm (x.1, x.2.2), x.2.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem roundPackingEquiv (f : X → Λ) (e : Λ ≃ Fin A × H)
    (fiber : ∀ l, {x // f x = l} ≃ I) :
    ∃ E : X ≃ RoundState A I H,
      ∀ a i h, f (E.symm (a,i,h)) = e.symm (a,h) := by
  let b : X ≃ Λ × I := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨b.trans (roundReorder e), ?_⟩
  intro a i h
  change (b (b.symm (e.symm (a,h),i))).1 = e.symm (a,h)
  rw [b.apply_symm_apply]

variable [Fintype X] [Fintype I]

theorem roundPacking (f : X → Λ) (e : Λ ≃ Fin A × H)
    (fiber : ∀ l, Fintype.card {x // f x = l} = Fintype.card I) :
    ∃ E : X ≃ RoundState A I H,
      ∀ a i h, f (E.symm (a,i,h)) = e.symm (a,h) :=
  roundPackingEquiv f e (fun l => Fintype.equivOfCardEq (fiber l))

/-- Fibres may have different sizes. The extra slot identifies the block
inside one fibre. No ordering on the original labels is required. -/
theorem roundPackingBlocks (f : X → Λ) (n : Λ → ℕ)
    (e : (Σ l, Fin (n l)) ≃ Fin A × H)
    (fiber : ∀ l, Fintype.card {x // f x = l} = n l * Fintype.card I) :
    ∃ E : X ≃ RoundState A I H,
      ∀ a i h, f (E.symm (a,i,h)) = (e.symm (a,h)).1 := by
  let b : ∀ l, {x // f x = l} ≃ Fin (n l) × I := fun l =>
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, fiber])
  let pack : (Σ l, Fin (n l) × I) ≃ (Σ l, Fin (n l)) × I :=
    { toFun := fun x => (⟨x.1,x.2.1⟩,x.2.2)
      invFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight b).trans pack)
  refine ⟨g.trans (roundReorder e), ?_⟩
  intro a i h
  change (g (g.symm (e.symm (a,h),i))).1.1 = (e.symm (a,h)).1
  rw [g.apply_symm_apply]

variable [Fintype Λ] [Fintype H]

theorem roundPackingCard (f : X → Λ) (hΛ : Fintype.card Λ = A * Fintype.card H)
    (fiber : ∀ l, Fintype.card {x // f x = l} = Fintype.card I) :
    ∃ E : X ≃ RoundState A I H,
      ∀ a i j h, f (E.symm (a,i,h)) = f (E.symm (a,j,h)) := by
  let e : Λ ≃ Fin A × H := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod, Fintype.card_fin, hΛ])
  obtain ⟨E,hE⟩ := roundPacking f e fiber
  exact ⟨E, fun a i j h => (hE a i h).trans (hE a j h).symm⟩

theorem roundPackingDivisible (f : X → Λ)
    (hsize : Fintype.card X = A * (Fintype.card I * Fintype.card H))
    (hd : ∀ l, Fintype.card I ∣ Fintype.card {x // f x = l}) :
    ∃ E : X ≃ RoundState A I H,
      ∀ a i j h, f (E.symm (a,i,h)) = f (E.symm (a,j,h)) := by
  by_cases hI : Fintype.card I = 0
  · let E : X ≃ RoundState A I H := Fintype.equivOfCardEq
      (by rw [hsize]; simp [RoundState])
    exact ⟨E, fun _ i => False.elim ((Fintype.card_eq_zero_iff.mp hI).false i)⟩
  choose n hn using hd
  have hf (l : Λ) : Fintype.card {x // f x = l} = n l * Fintype.card I :=
    (hn l).trans (Nat.mul_comm _ _)
  have hc : Fintype.card (Σ l, Fin (n l)) = A * Fintype.card H := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hI)
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Fintype.card_sigma, hsize] at h
    simp_rw [hf] at h
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_mul]
    exact h.trans (by ring)
  let e : (Σ l, Fin (n l)) ≃ Fin A × H := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod, Fintype.card_fin, hc])
  obtain ⟨E,hE⟩ := roundPackingBlocks f n e hf
  exact ⟨E, fun a i j h => (hE a i h).trans (hE a j h).symm⟩

end
end Q484.MovingCompare
