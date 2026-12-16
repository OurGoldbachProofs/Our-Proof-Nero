import Q484.General.FiberLetter
import Q484.Criterion.RegisterModel
namespace Q484.General
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem fiber_register_model {Ξ : Type} {k m₂ d : ℕ}
    (Z : Ξ → Matrix X X F)
    (encode : Fin d × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (index : Fin (m*s) × Bool → J → Ξ) (S : Finset J)
    (fiber : OrbitFiber (m₂ := m₂) Z τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (allowed : ∀ t j, j ∈ S → ∃ t₀ l, boundedLetter m₂ l ∧ encode t₀ l = index t j)
    (hop : ∀ t j, j ∈ S → (op t j).map (eval a) = Z (index t j))
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * α) ≤ δ)
    (ha : ∀ t x y, ‖(((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ x y‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * B₁) ≤ coreBound)
    (hk : 0 < k)
    (hwidth : ∀ t, ((c t).map τ).rank + S.card * 2^(U^2) ≤ width ∨
      (((c t).map τ).rank ≤ r₁ ∧ S.card ≤ (waveIndices x).card ∧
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
  obtain ⟨U₀,M,i,p,err,fee,hpi,hi',hp',hM,hn,ht,letters⟩ :=
    fiber_letter Z τ encode Core A Rep U r₁ x bound B₁ b₁ α fiber
  have spec := fun t => letters a (op t) (index t) S (allowed t) (hop t)
  have hsum : err + fee ≤ 2^(U^2) :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < k * (3 * 2^k))).trans hn
  refine polynomial_register_model i p hpi τ a scale out input op w c
    (fun t j => U₀ (index t j)) (fun t j => M (index t j))
    (fun _ _ => err) (fun _ _ => fee) (fun _ _ => α) S
    (fun t => (spec t).1) (fun t => (spec t).2.1) R δ hd he ha ho hi
    bound bound coreBound cap entryBound budget digits width hb hb hR hc hp' hi'
    (fun _ _ => B₁) (fun t j _ => hM (index t j)) hcore ?_
    hbudget hleft hright hcap hentry hdigits tolerance htol
  intro t
  simp only [Finset.sum_const, smul_eq_mul]
  have hs := Nat.mul_le_mul_left S.card hsum
  rw [Nat.mul_add] at hs
  rcases hwidth t with hw | ⟨hc₀,hs₀,hw⟩
  · omega
  · have ht₀ := (Nat.le_floor ht).trans hw
    have hs₁ := Nat.mul_le_mul hs₀
      (Nat.le_mul_of_pos_left (err + fee) (by positivity : 0 < k * (3 * 2^k)))
    rw [Nat.mul_add S.card] at hs₁
    omega
end Q484.General

