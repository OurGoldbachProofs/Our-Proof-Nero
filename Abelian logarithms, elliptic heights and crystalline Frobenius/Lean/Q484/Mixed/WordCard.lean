import Q484.Readout.CollectWords

namespace Q484.Mixed
open Q484.Readout
open scoped Classical
noncomputable section

variable {d n : ℕ}

private theorem count_positions (w : Fin n → Fin d) (i : Fin d) :
    Fintype.card {j // w j = i} = wordIndex ⟨n, w⟩ i := by
  rw [Fintype.card_subtype]
  simp [wordIndex]

private def assemble (k : Fin d → ℕ)
    (u : Σ w : {w : Fin n → Fin d // wordIndex ⟨n, w⟩ = k},
      ∀ i, Fin (k i) ≃ {j // w.val j = i}) : (Σ i, Fin (k i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight u.2).trans (Equiv.sigmaFiberEquiv u.1.val)

private theorem recover (k : Fin d → ℕ)
    (u : Σ w : {w : Fin n → Fin d // wordIndex ⟨n, w⟩ = k},
      ∀ i, Fin (k i) ≃ {j // w.val j = i}) (j : Fin n) :
    u.1.val j = ((assemble k u).symm j).1 := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (assemble k u).surjective j
  rw [Equiv.symm_apply_apply]
  exact (u.2 i t).property

private theorem assemble_bijective (k : Fin d → ℕ) :
    Function.Bijective (assemble (n := n) k) := by
  constructor
  · rintro ⟨w, e⟩ ⟨v, f⟩ h
    have hv : w = v := by
      apply Subtype.ext
      funext j
      exact (recover k ⟨w, e⟩ j).trans (by rw [h]; exact (recover k ⟨v, f⟩ j).symm)
    subst v
    have he : e = f := by
      funext i
      apply Equiv.ext
      intro t
      apply Subtype.ext
      exact congrArg (fun g : (Σ i, Fin (k i)) ≃ Fin n => g ⟨i, t⟩) h
    rw [he]
  · intro g
    let w := fun j => (g.symm j).1
    let f (i : Fin d) (t : Fin (k i)) : {j // w j = i} :=
      ⟨g ⟨i, t⟩, by simp [w]⟩
    have hf (i : Fin d) : Function.Bijective (f i) := by
      constructor
      · intro a b h
        have he : (Sigma.mk i a : Σ i, Fin (k i)) = ⟨i, b⟩ :=
          g.injective (congrArg Subtype.val h)
        exact eq_of_heq (Sigma.mk.inj he).2
      · rintro ⟨j, hj⟩
        obtain ⟨⟨l, t⟩, rfl⟩ := g.surjective j
        have hl : l = i := by simpa [w] using hj
        subst l
        exact ⟨t, rfl⟩
    let e := fun i => Equiv.ofBijective (f i) (hf i)
    have hw : wordIndex ⟨n, w⟩ = k := by
      funext i
      rw [← count_positions, ← Fintype.card_congr (e i), Fintype.card_fin]
    refine ⟨⟨⟨w, hw⟩, e⟩, ?_⟩
    apply Equiv.ext
    rintro ⟨i, t⟩
    rfl

private theorem equiv_card {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : Fintype.card A = Fintype.card B) :
    Fintype.card (A ≃ B) = (Fintype.card A).factorial := by
  classical
  rw [← Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) (Fintype.equivOfCardEq h)),
    Fintype.card_perm]

theorem word_card (k : Fin d → ℕ) :
    (Finset.univ.filter (fun w : Fin (∑ i, k i) → Fin d => wordIndex ⟨_, w⟩ = k)).card *
      (∏ i, (k i).factorial) = (∑ i, k i).factorial := by
  classical
  have h := Fintype.card_congr
    (Equiv.ofBijective _ (assemble_bijective (n := ∑ i, k i) k))
  rw [Fintype.card_sigma] at h
  erw [equiv_card (A := Σ i, Fin (k i)) (B := Fin (∑ i, k i))
    (by simp [Fintype.card_sigma])] at h
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  refine Eq.trans ?_ h
  rw [← Fintype.card_subtype, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  erw [equiv_card (A := Fin (k i)) (B := {j // w.val j = i})
    (by rw [Fintype.card_fin, count_positions, w.property]), Fintype.card_fin]

end
end Q484.Mixed
