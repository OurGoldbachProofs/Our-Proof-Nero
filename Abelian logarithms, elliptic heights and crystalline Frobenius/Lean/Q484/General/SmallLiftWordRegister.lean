import Q484.General.FiberWord
import Q484.Compression.ProductBounds
import Q484.Criterion.RegisterModel
namespace Q484.General
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
private theorem lift_core_word_norm {Ξ : Type} (M : Ξ → Matrix Core Core ℂ) {B : ℝ}
    (h : ∀ l u v, ‖M l u v‖ ≤ B) (l : List Ξ) :
    ∀ u v, ‖(l.map M).prod u v‖ ≤ ((Fintype.card Core : ℝ) * B)^l.length := by
  induction l with
  | nil =>
    intro u v
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split <;> simp
  | cons j l ih =>
    intro u v
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_assoc]
    exact productEntry_norm_le (h j) ih u v

theorem small_lift_word_register_model {Ξ : Type} {k m₂ d : ℕ}
    (Z : Ξ → Matrix X X F)
    (encode : Fin d × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (index : Fin (m*s) × Bool → J → List Ξ) (S : Finset J)
    (fiber : OrbitFiber (m₂ := m₂) Z τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hlen : ∀ t j, j ∈ S → index t j ≠ [] ∧ (index t j).length ≤ k * (3 * 2^k))
    (allowed : ∀ t j, j ∈ S → ∀ q ∈ index t j, ∃ t₀ l, boundedLetter m₂ l ∧ encode t₀ l = q)
    (shift : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (corr lift : Fin (m*s) × Bool → J → Matrix X X F)
    (hop : ∀ t j, j ∈ S → op t j = shift t j * (corr t j).map C + (lift t j).map C)
    (hshift : ∀ t j, j ∈ S → (shift t j).map (eval a) = ((index t j).map Z).prod)
    (extra : Fin (m*s) × Bool → J → ℕ)
    (hextra : ∀ t j, j ∈ S → ((corr t j).map τ - 1).rank ≤ extra t j)
    (liftError : Fin (m*s) × Bool → J → ℝ)
    (hlift : ∀ t j, j ∈ S → ∀ x y, ‖(lift t j).map τ x y‖ ≤ liftError t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * ((index t j).length * (Fintype.card X * B)^(index t j).length * α + liftError t j)) ≤ δ)
    (ha : ∀ t x y, ‖(((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ x y‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * ((Fintype.card Core:ℝ) * B₁)^(index t j).length) ≤ coreBound)
    (hwidth : ∀ t, ((c t).map τ).rank + (∑ j ∈ S, extra t j) + S.card * 2^(U^2) ≤ width ∨
      (((c t).map τ).rank + (∑ j ∈ S, extra t j) ≤ r₁ ∧ S.card ≤ (waveIndices x).card ∧
        ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width))
    (hbudget : (Fintype.card X : ℝ)^2 * bound * R * bound + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (bound * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * bound) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  obtain ⟨U₀,M,i,p,err,fee,hpi,hi',hp',hM,hn,ht,words⟩ :=
    fiber_word Z τ encode Core A Rep U r₁ x bound B₁ b₁ α B fiber hB hα hb₁
  let n := k * (3 * 2^k)
  have spec := fun t j hj => words (index t j) (hlen t j hj).1 (allowed t j hj)
  refine polynomial_register_model i p hpi τ a scale out input op w c
    (fun t j => ((index t j).map U₀).prod)
    (fun t j b => ((index t j).map fun l => M l b).prod)
    (fun t j => n * err + extra t j) (fun _ _ => n * fee)
    (fun t j => (index t j).length * (Fintype.card X * B)^(index t j).length * α + liftError t j) S
    ?_ ?_ R δ hd he ha ho hi
    bound bound coreBound cap entryBound budget digits width hb hb hR hc hp' hi'
    (fun t j => ((Fintype.card Core:ℝ) * B₁)^(index t j).length)
    (fun t j _ b => lift_core_word_norm (fun l => M l b) (fun l => hM l b) (index t j)) hcore ?_
    hbudget hleft hright hcap hentry hdigits tolerance htol
  · intro t j hj
    obtain ⟨L,E,heq,hr,hE⟩ := (spec t j hj).2.2
    rw [← hshift t j hj] at heq
    have hr₀ : L.rank ≤ n * err := hr.trans (Nat.mul_le_mul_right _ (hlen t j hj).2)
    let A := ((shift t j).map (eval a)).map τ
    let D := (corr t j).map τ - 1
    refine ⟨L + A * D, E + (lift t j).map τ, ?_, ?_, ?_⟩
    · rw [hop t j hj, column_op_eval]
      unfold D
      rw [Matrix.mul_sub, Matrix.mul_one]
      unfold A
      rw [heq]
      abel
    · exact (rankSumBound _ _).trans (Nat.add_le_add hr₀
        ((Matrix.rank_mul_le_right _ _).trans (hextra t j hj)))
    · intro x y
      rw [Matrix.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hE x y) (hlift t j hj x y))
  · intro t j hj
    exact (spec t j hj).1.trans (Nat.mul_le_mul_right _ (hlen t j hj).2)
  · intro t
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hs : S.card * (n * (err + fee)) ≤ S.card * 2^(U^2) :=
      Nat.mul_le_mul_left S.card hn
    rw [Nat.mul_add n, Nat.mul_add S.card] at hs
    rcases hwidth t with hw | ⟨hc₀,hs₀,hw⟩
    · omega
    · have ht₀ := (Nat.le_floor ht).trans hw
      have hs₁ := Nat.mul_le_mul_right (n * (err + fee)) hs₀
      conv_lhs at hs₁ => rw [Nat.mul_add n, Nat.mul_add S.card]
      unfold n at *
      omega
end Q484.General


