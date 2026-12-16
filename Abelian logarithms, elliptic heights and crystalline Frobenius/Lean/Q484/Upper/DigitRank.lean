import Q484.Tensor.CompressedCost

namespace Q484.Upper
open Q484.Tensor

variable {K Λ Ξ X S Γ : Type} [Field K] [Fintype X]

private theorem singleton_word_cost (v : K →+* ℂ) (gap D : ℕ)
    (cost : Λ → ℕ) (hd : ∀ l, cost l ≤ D)
    (ts : List (K × List Λ)) (hs : ∀ t ∈ ts, t.2.length = 1) :
    let mapped := ts.map fun t => (v t.1, t.2)
    (mapped.map fun t => if t.2.isEmpty then gap else 0).sum +
      (mapped.map fun t => (t.2.map cost).sum).sum ≤ ts.length * D := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hs t (by simp)
    have one : ∃ l, t.2 = [l] := by
      cases hw : t.2 with
      | nil => simp [hw] at ht
      | cons l tail =>
        have htail : tail = [] := by simpa [hw] using ht
        exact ⟨l, by rw [htail]⟩
    obtain ⟨l, hl⟩ := one
    have hi := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    have h := hd l
    simp [hl, Nat.succ_mul] at hi ⊢
    omega

/-- The outer words in shiftedFull have one letter. Only the inner
digit expansion can incur a projection charge. -/
theorem digitRank (v : K →+* ℂ) (terms : S → List (K × List Λ))
    (C : S → Matrix X X K) (gap : ℕ) (digit : Λ → List Ξ)
    (error : Ξ → Matrix X X ℂ) (charge : Ξ → ℕ) (r w D : ℕ)
    (len : ∀ a, (terms a).length = w ∧ ∀ t ∈ terms a, t.2.length = 1)
    (hr : ∀ a, ((C a).map v).rank ≤ r)
    (hd : ∀ l, digitCost gap digit error charge l ≤ D) :
    let coeff := fun a => (terms a).map fun c => (v c.1, c.2)
    ∀ a, ((C a).map v).rank +
      (((coeff a).map fun t => if t.2.isEmpty then gap else 0).sum +
       ((coeff a).map fun t => (t.2.map (digitCost gap digit error charge)).sum).sum)
        ≤ r + w * D := by
  intro coeff a
  refine Nat.add_le_add (hr a) ?_
  rw [← (len a).1]
  exact singleton_word_cost v gap D _ hd (terms a) (len a).2

theorem digitRankFamily (v : Γ → K →+* ℂ) (terms : S → List (K × List Λ))
    (C : S → Matrix X X K) (gap : ℕ) (digit : Λ → List Ξ)
    (error : Γ → Ξ → Matrix X X ℂ) (charge : Γ → Ξ → ℕ) (r w : ℕ) (D : Γ → ℕ)
    (len : ∀ a, (terms a).length = w ∧ ∀ t ∈ terms a, t.2.length = 1)
    (hr : ∀ a (σ : K →+* ℂ), ((C a).map σ).rank ≤ r)
    (hd : ∀ g l, digitCost gap digit (error g) (charge g) l ≤ D g) :
    let coeff := fun g a => (terms a).map fun c => (v g c.1, c.2)
    ∀ g a, ((C a).map (v g)).rank +
      (((coeff g a).map fun t => if t.2.isEmpty then gap else 0).sum +
       ((coeff g a).map fun t =>
         (t.2.map (digitCost gap digit (error g) (charge g))).sum).sum)
        ≤ r + w * D g := by
  intro coeff g
  exact digitRank (v g) terms C gap digit (error g) (charge g) r w (D g) len
    (fun a => hr a (v g)) (hd g)

end Q484.Upper
