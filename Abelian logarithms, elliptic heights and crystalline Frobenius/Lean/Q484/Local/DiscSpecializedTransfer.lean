import Q484.Criterion.SpecializeEval
import Q484.Local.DiscReceivingRows
import Q484.Local.DiscGridTransfer
import Q484.Local.DiscMatrixTransfer
import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import Q484.Local.DiscOffsetSeries

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Q484.PositiveSection


theorem discSpecializedTransfer {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : ∀ x, receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label (discShear b x) none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (ry : ∀ y, accept y → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (rx : ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S) :
    let Φ := discShear b
    let a := fun x j => zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J x j)
    let original := shiftedJet S idx (Φ.trans ((1 : Equiv.Perm (FullGrid (Fin n) N)).trans Φ.symm))
      (fun x j => if accept (Φ x) then
        σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j)
        else eval v (MvPolynomial.map σ.toRingHom (a (Φ x) j)))
    let B := M * (max 1 H) ^ q.totalDegree / δ ^ J
    (∀ i j, ‖(original - ((waveShear (shiftPerm S idx Φ) (shiftedJet S idx 1 a)).map
      (MvPolynomial.map σ.toRingHom)).map (eval v)) i j‖ ≤ B * (1/2 : ℝ)^(A+1)) ∧
    ∀ i j, accept (Φ (idx j).1) → ‖original i j‖ ≤ B := by
  intro Φ a original B
  have hm := (norm_nonneg _).trans (hq 0)
  have hH := le_max_left (1 : ℝ) H
  have hp : 0 ≤ B := by unfold B; positivity
  refine discMatrixTransfer S hj idx Φ 1 σ.toRingHom v a
    (fun x j => σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j))
    accept (ε := B * (1/2 : ℝ)^(A+1)) (mul_nonneg hp (by positivity)) hp ?_ ?_
  · intro x hx j hj'
    dsimp only [a]
    rw [Q484.Criterion.zeroSpecialize_map_eval]
    exact discGridTransfer ctrl hD τ σ h Q label x (Φ x) v rfl (fun _ => rfl)
      zero (marked x) add ultra hd hd1 (ht x.1) hv (rx x hx) (ry _ hx) q hq A J j hj'
  intro x hx j hj'
  have hq' : ‖σ.toRingHom ((x.1.val : F)/N)‖ ≤ 1 := by
    simpa only [map_div₀, map_natCast] using ht x.1
  have hc := letterCoordinates_gauss C Q label (h.symm (.inl ())) (shiftBlock h) D x
    σ.toRingHom hd.le hd1 hH hq' (fun keep r t m =>
      (discRowGauss ctrl hD τ σ Q label x (rx x hx) keep r t m).trans (le_max_right 1 H))
  have he := discLetterGauss σ.toRingHom ultra q _ hd.le hH hc hq j
  unfold B
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 hj') (norm_nonneg _)).trans he

end Q484.Local
