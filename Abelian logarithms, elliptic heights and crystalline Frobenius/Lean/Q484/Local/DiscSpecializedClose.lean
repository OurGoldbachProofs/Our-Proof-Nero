import Q484.Criterion.SpecializeEval
import Q484.Local.DiscReceivingRows
import Q484.Local.DiscGridTransfer
import Q484.Local.DiscNumericTail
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


theorem discSpecializedClose {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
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
    (bitsMax d A J : ℕ) (prec : ℝ)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ (2:ℝ)^bitsMax) (hdeg : q.totalDegree ≤ d)
    (budget : (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
       40*prec*Real.log 2 ≤ ((A:ℝ)+1)*Real.log 2)
    {T : Type} [NormedField T] [Algebra F T] (φ : T →+* L) (iso : Isometry φ)
    (compat : ∀ a, φ (algebraMap F T a) = σ a)
    (z : Fin n → T) (hz : φ ∘ z = v) :
    ∀ y, accept (discShear b y) → ∀ j, (∑ t, j t) ≤ J →
      ‖eval z (MvPolynomial.map (algebraMap F T) (zeroSpecialize
        (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J (discShear b y) j))) -
          algebraMap F T (letterCoeff q
            (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D y) j)‖ ≤
        (2:ℝ)^(-40*prec) := by
  intro y hy j hj
  have hn (a : T) : ‖φ a‖ = ‖a‖ := by
    simpa only [map_zero, dist_zero_right] using iso.dist_eq a 0
  have hc : φ.comp (algebraMap F T) = σ.toRingHom := RingHom.ext compat
  have he (P : MvPolynomial (Fin n) F) :
      φ (eval z (MvPolynomial.map (algebraMap F T) P)) = eval v (MvPolynomial.map σ.toRingHom P) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, eval₂_comp_left, hc, hz]
  rw [← hn, map_sub, he, compat, Q484.Criterion.zeroSpecialize_map_eval]
  refine (discGridTransfer ctrl hD τ σ h Q label y (discShear b y) v rfl (fun _ => rfl)
    zero (marked y) add ultra hd hd1 (ht y.1) hv (rx y hy) (ry _ hy) q hq A J j hj).trans ?_
  refine le_trans ?_ (discNumericTail bitsMax d A J hd budget)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left 1 H) hdeg)
      (by positivity)) (by positivity)) (by positivity)

end Q484.Local
