import Q484.Compression.Rectangle
import Q484.Compression.Diagonal
import Q484.Compression.Projection

namespace Q484.Compression

variable {T G I S L E : Type*} [AddCommGroup T] [AddCommGroup G]
  [Fintype T] [Fintype G] [Fintype I]
  [DecidableEq T] [DecidableEq G] [DecidableEq I]
  [DecidableEq (AddChar T ℂ)] [DecidableEq (AddChar G ℂ)] {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem rectangle_chain (nodes : AddChar T ℂ → Fin m → ℂ)
    (sep : ∀ φ, Function.Injective (nodes φ))
    (e : (AddChar T ℂ × Fin m) ↪ (I × G))
    (a : L → G) (χ : L → AddChar T ℂ) (c δ : L → ℂ) (bad : L → Finset (I × G))
    (good : ∀ l j, j ∉ bad l → ∃ x z, e x = j ∧ e z = blockTranslation (a l) j ∧
        (∀ t, z.1 t = x.1 t * χ l t) ∧ nodes z.1 z.2 = nodes x.1 x.2 + δ l)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (T × Fin m) ℂ) (input : Matrix (T × Fin m) E ℂ) :
    let B := fun l => truncatedProductMatrix (m := m)
      (fun t k => c l * χ l t * δ l ^ k.val / (k.val.factorial : ℂ))
    let M := fun l => Matrix.diagonal (fun q : I × AddChar G ℂ => c l * q.2 (-(a l)))
    ∃ i : Matrix (I × AddChar G ℂ) (T × Fin m) ℂ,
    ∃ p : Matrix (T × Fin m) (I × AddChar G ℂ) ℂ,
    (∀ s, (i * station B (terms s) * p - station M (terms s)).rank ≤
      ((terms s).map fun t => if t.2.isEmpty then
        Fintype.card (I × AddChar G ℂ) - Fintype.card (T × Fin m) else 0).sum +
      ((terms s).map fun t => (t.2.map fun l => (bad l).card).sum).sum) ∧
    ∀ w : List S, out * p * (w.map fun s => i * station B (terms s) * p).prod *
      (i * input) = out * (w.map fun s => station B (terms s)).prod * input := by
  intro B M
  obtain ⟨i,p,hp,h⟩ := compress_rectangle nodes sep e
  refine ⟨i,p,?_,fun w => padded_chain i p hp (fun s => station B (terms s)) w out input⟩
  intro s
  rw [← rank_projection_sub_one i p hp]
  exact diagonal_station_rank i p hp B M (fun l => (bad l).card)
    (fun l => h (a l) (χ l) (c l) (δ l) (bad l) (good l)) (terms s)

end Q484.Compression
