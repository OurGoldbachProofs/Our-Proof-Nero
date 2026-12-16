import Q484.Tensor.UniformIndex
import Q484.Tensor.UniformEmbed
import Q484.Tensor.UniformBlock
import Q484.Tensor.UniformRank

namespace Q484.Tensor
open Q484.Compression
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private theorem uniform_cost {Ξ : Type} (w : List Ξ) (cost : Ξ → ℕ) {x s t : ℕ}
    (hx : x ≤ s) (hs : s ≤ t) :
    ((if w.isEmpty then s-x else 0) + (w.map cost).sum) + (t-s) ≤
    (if w.isEmpty then t-x else 0) + (w.map (fun j => cost j + (t-s))).sum := by
  cases w with
  | nil => simp; omega
  | cons j w =>
    have hw : (w.map cost).sum ≤ (w.map (fun j => cost j + (t-s))).sum := by
      induction w with
      | nil => simp
      | cons j w ih => simp only [List.map_cons,List.sum_cons]; omega
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    omega

theorem uniform_grid {Y X A I Ξ : Type} [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (a r : ℕ) (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
    (cost : Ξ → ℕ) (bound B₁ : ℝ) (hr : 0 < r)
    (ha : Fintype.card A * ((Fintype.card I + r - 1)/r) ≤ a)
    (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (grid : ∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
      (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      ∀ w : List Ξ, (i * (w.map U₀).prod * p -
        repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
          (w.map cost).sum)
    (hM : ∀ j a i l, ‖M j a i l‖ ≤ B₁) :
    let extra := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    ∃ M' : Ξ → Fin a → Matrix Y Y ℂ,
      (∃ i : Matrix ((Y × Fin a) × Fin r) X ℂ, ∃ p : Matrix X ((Y × Fin a) × Fin r) ℂ,
        p * i = 1 ∧ (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ w : List Ξ, (i * (w.map U₀).prod * p -
          repeatedBlock (Fin r) (Matrix.blockDiagonal (fun a => (w.map fun l => M' l a).prod))).rank ≤
          (if w.isEmpty then Fintype.card ((Y × Fin a) × Fin r) - Fintype.card X else 0) +
            (w.map (fun j => cost j + extra)).sum) ∧
      (∀ j a i l, ‖M' j a i l‖ ≤ B₁) := by
  intro extra
  obtain ⟨u,owner,ho,_⟩ := uniformIndex A I a r hr ha
  obtain ⟨i,p,hpi,hi,hp,hw⟩ := grid
  let e := uniformEmbedding Y u
  let M' := fun j z => (owner z).elim (0 : Matrix Y Y ℂ) (M j)
  refine ⟨M',⟨embedRows e i,embedCols e p,(embed_mul e i p).trans hpi,
    embedRows_le e i hbound hi,embedCols_le e p hbound hp,?_⟩,?_⟩
  · intro w
    have hx : Fintype.card X ≤ Fintype.card ((Y × A) × I) := by
      have h := (Matrix.rank_mul_le_left p i).trans (Matrix.rank_le_card_width p)
      rw [hpi,Matrix.rank_one] at h
      exact h
    have hsub (z : Fin a) (b : A) (hz : owner z = some b) :
        (w.map fun l => M' l z).prod = (w.map fun l => M l b).prod := by
      simp [M',hz]
    obtain ⟨hdiag,_,hout⟩ := uniformBlock u owner ho
      (fun b => (w.map fun l => M l b).prod) (fun z => (w.map fun l => M' l z).prod) hsub
    rw [embed_sandwich]
    refine le_trans (uniform_pad_rank e _ _ _ (Matrix.ext hdiag)
      (fun y hy x => hout x y hy)) ?_
    exact (Nat.add_le_add_right (hw w) _).trans
      (uniform_cost w cost hx (Fintype.card_le_of_embedding e))
  · intro j z b c
    cases hz : owner z with
    | none => simpa [M',hz] using hB
    | some l => simpa [M',hz] using hM j l b c

end Q484.Tensor
