import Q484.Local.WeightedLetterIdentity
import Q484.Local.PolynomialRowBits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth MvPolynomial
noncomputable section
private theorem letterIdentityBound {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (i : F) (bits D : ℕ) (rad : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ) (U : Matrix Y Y F)
    {B : ℝ} (hU : jetPresentationBound S e p i bits D rad chart U B)
    (ρ : F →+* ℂ) (hr : ∀ x, 0 < rad x ρ)
    (actual : MvPolynomial σ F → X → (Fin d → ℕ) → F)
    (hactual : ∀ q : MvPolynomial σ F, q.totalDegree ≤ D →
      ∀ x (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => ρ (actual q x k) * (rad x ρ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (chart x ρ v) (MvPolynomial.map ρ q))) :
    ∃ q : MvPolynomial σ F, U = shiftedJet S e p (actual q) ∧ q.totalDegree ≤ D ∧ (∀ (τ : F →+* ℂ) j, ‖τ (q.coeff j)‖ ≤ B) ∧
      ∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i := by
  obtain ⟨a,q,hu,hd,hcoeff,hden,ha⟩ := hU
  refine ⟨q, ?_, hd, hcoeff, hden⟩
  have he : a = actual q := by
    funext x k
    let b := fun t : Fin d → ℕ =>
      (ρ (a x t) - ρ (actual q x t)) * (rad x ρ : ℂ) ^ (∑ l, t l)
    have hs (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) :
        HasSum (fun t => b t * ∏ l, v l ^ t l) (0 : ℂ) := by
      simpa only [b, sub_mul, sub_self, Pi.sub_apply] using
        (ha x ρ v hv).sub (hactual q hd x v hv)
    have hc : Summable (fun t => ‖b t‖) := by
      simpa using (hs (fun _ => 1) (by simp)).summable.norm
    have hb := polycircle_series_coeff_le b k (fun _ => 0) hc hs
      (show ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ‖(0 : ℂ)‖ ≤ 0 from by simp)
    have hz : b k = 0 := norm_le_zero_iff.mp hb
    have hn : (rad x ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr x).ne'
    exact ρ.injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn)))
  rw [he] at hu
  exact hu


variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total}

set_option maxHeartbeats 2400000 in
theorem weightedLetterIdentityBound {Y : Type}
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
    (U : Matrix Y Y L) {B : ℝ} (hU : jetPresentationBound S idx p root bits bound r z U B) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C c good (fun l => D l) ∧
      ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L,
        U = shiftedJet S idx p (fun x => letterCoeff q (letterCoordinates C Q label i e (fun l => D l) x)) ∧
        q.totalDegree ≤ bound ∧ (∀ (τ : L →+* ℂ) j, ‖τ (q.coeff j)‖ ≤ B) ∧ ∀ j, ∃ l m : ℤ,
          (2 : L)^bits * q.coeff j = (l : L) + (m : L) * root := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hd,hzero,hs⟩ := dir
  refine ⟨D,hd,letterIdentityBound S idx p root bits bound r z U hU ψ hr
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

namespace Q484.Main
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local
set_option maxHeartbeats 4200000 in
theorem polynomialRowBits.extractJet {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r₀ : ℝ) (raw : Matrix Y Y L) (ψ : L →+* ℂ)
    (hp : polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im r₀ raw) :
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    letI := (sectionConstants C).toAlgebra
    ∃ bits : ℕ, bits ≤ bitsMax ∧
    ∃ Δ : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C params good (fun j => Δ j) ∧
      ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L,
        raw = shiftedJet S idx 1 (fun x => letterCoeff q
          (letterCoordinates C Q label i e (fun j => Δ j) x)) ∧
        q.totalDegree ≤ D ∧
        (∀ (τ : L →+* ℂ) j, ‖τ (q.coeff j)‖ ≤ B * Real.exp r₀ + 2 / (2 : ℝ)^bits) ∧
        ∀ j, ∃ l m : ℤ, (2 : L)^bits * q.coeff j = (l : L) + (m : L) * algebraMap K L im := by
  obtain ⟨bits,rad,hbits,hr,z,dir,_,h0,_,hu⟩ := hp
  exact ⟨bits,hbits,weightedLetterIdentityBound C params good Q label i e rad z dir ψ
    (fun x => hr x ψ) (fun x hx => h0 x hx ψ) S idx 1 _ bits _ raw hu⟩

end Q484.Main

