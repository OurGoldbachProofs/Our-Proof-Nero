import Q484.Local.LetterIdentity
import Q484.Readout.WeightedGrid
import Q484.Readout.SeriesAffine
import Q484.Readout.SeriesInflate

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth MvPolynomial
noncomputable section

variable {F σ : Type} [Field F] {d : ℕ}

def letterPower (a : (Fin d → ℕ) → F) : ℕ → (Fin d → ℕ) → F
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => jetConvolution (letterPower a n) a

def letterProduct (a : σ → (Fin d → ℕ) → F) (m : σ →₀ ℕ) :
    List σ → (Fin d → ℕ) → F
  | [] => fun k => if k = 0 then 1 else 0
  | i :: l => jetConvolution (letterPower (a i) (m i)) (letterProduct a m l)

def letterCoeff (q : MvPolynomial σ F) (a : σ → (Fin d → ℕ) → F) (k : Fin d → ℕ) :=
  ∑ m ∈ q.support, q.coeff m * letterProduct a m m.support.toList k

theorem letterCoeff_sum (ψ : F →+* ℂ) (q : MvPolynomial σ F) (a : σ → (Fin d → ℕ) → F)
    (w : Fin d → ℂ) (z : σ → ℂ)
    (ha : ∀ i, HasSum (fun k => ψ (a i k) * ∏ j, w j ^ k j) (z i)) :
    HasSum (fun k => ψ (letterCoeff q a k) * ∏ j, w j ^ k j)
      (eval z (MvPolynomial.map ψ q)) := by
  have one : HasSum (fun k : Fin d → ℕ => ψ (if k = 0 then 1 else 0) *
      ∏ j, w j ^ k j) 1 := by
    refine (hasSum_ite_eq (0 : Fin d → ℕ) (1 : ℂ)).congr_fun ?_
    intro k
    by_cases h : k = 0
    · subst k; simp
    · simp [h, Ne.symm h]
  have hp (i : σ) (n : ℕ) : HasSum (fun k => ψ (letterPower (a i) n k) *
      ∏ j, w j ^ k j) (z i ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih => rw [pow_succ]; exact jetConvolution_hasSum ψ _ _ w ih (ha i)
  have hm (m : σ →₀ ℕ) (l : List σ) : HasSum (fun k => ψ (letterProduct a m l k) *
      ∏ j, w j ^ k j) ((l.map fun i => z i ^ m i).prod) := by
    induction l with
    | nil => exact one
    | cons i l ih => exact jetConvolution_hasSum ψ _ _ w (hp i (m i)) ih
  have ht (m : σ →₀ ℕ) : HasSum (fun k => ψ (letterProduct a m m.support.toList k) *
      ∏ j, w j ^ k j) (∏ i ∈ m.support, z i ^ m i) := by
    simpa using hm m m.support.toList
  have he : eval z (MvPolynomial.map ψ q) =
      ∑ m ∈ q.support, ψ (q.coeff m) * ∏ i ∈ m.support, z i ^ m i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    rfl
  rw [he]
  simpa only [letterCoeff, map_sum, map_mul, Finset.sum_mul, mul_assoc] using
    hasSum_sum (s := q.support) (fun m _ => (ht m).mul_left (ψ (q.coeff m)))

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total}

def letterCoordinates (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)) (x : FullGrid (Fin n) N) :
    Unit ⊕ (Option (Fin n) × ρ) → (Fin d → ℕ) → L :=
  if hx : chartKeep C Q label x then
    Sum.elim (fun _ => affineJet ((x.1.val : L) / N) i)
      (fun j => inflateJet (e j.1) (sectionJet C D (gridBlock Q label x j.1)
        (hx j.1) (C.coord j.2)))
  else 0

set_option maxHeartbeats 2400000 in
theorem weightedLetterIdentity {Y : Type}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (dir : gridDirections (E := E) C c good Q label e r z)
    (ψ : L →+* ℂ) (hr : ∀ x, 0 < r x ψ)
    (h0 : ∀ x, chartKeep C Q label x → ∀ v, (∀ l, ‖v l‖ = 1) →
      z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i)
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (p : Equiv.Perm (FullGrid (Fin n) N)) (root : L) (bits bound : ℕ)
    (U : Matrix Y Y L) (hU : jetPresentation S idx p root bits bound r z U) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C c good (fun l => D l) ∧
      ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L,
        U = shiftedJet S idx p (fun x => letterCoeff q (letterCoordinates C Q label i e (fun l => D l) x)) ∧
        q.totalDegree ≤ bound ∧ ∀ j, ∃ l m : ℤ,
          (2 : L)^bits * q.coeff j = (l : L) + (m : L) * root := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hd,hzero,hs⟩ := dir
  refine ⟨D,hd,letterIdentity S idx p root bits bound r z U hU ψ hr
    (fun q x => letterCoeff q (letterCoordinates C Q label i e (fun l => D l) x)) ?_⟩
  intro q _ x v hv
  let w := fun j => (r x ψ : ℂ) * v j
  have hh (u : Unit ⊕ (Option (Fin n) × ρ)) :
      HasSum (fun k => ψ (letterCoordinates C Q label i e (fun l => D l) x u k) *
        ∏ j, w j ^ k j) (z x ψ v u) := by
    by_cases hx : chartKeep C Q label x
    · rw [letterCoordinates, dif_pos hx]
      rcases u with ⟨⟩ | ⟨j,t⟩
      · rw [h0 x hx v hv]
        simpa only [Sum.elim_inl, map_div₀, map_natCast, w] using
          affineJet_hasSum ((x.1.val : L) / N) i ψ w
      · exact inflateJet_hasSum ψ (e j) _ w (hs x hx ψ v j t hv)
    · simp only [letterCoordinates, dif_neg hx, Pi.zero_apply, map_zero, zero_mul, hzero x hx ψ v hv]
      exact hasSum_zero
  simpa only [w, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc] using
    letterCoeff_sum ψ q _ w (z x ψ v) hh

end
end Q484.Local
