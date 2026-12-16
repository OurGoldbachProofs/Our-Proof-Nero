import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import Q484.Local.DiscOffsetSeries

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem discGridTransfer {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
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
    (x y : FullGrid (Fin n) N) (v : Fin n → L)
    (hxy : x.1 = y.1) (fixed : ∀ c, x.2.2 c = y.2.2 c)
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label y none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ‖(x.1.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (rx : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (ry : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    ‖eval (discParameter v) (MvPolynomial.map σ.toRingHom (discLetter h C label
      (h.symm (.inl ())) (shiftBlock h) D q A J y j)) -
      σ (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) j)‖ ≤
      M * (max 1 H) ^ q.totalDegree / δ ^ J * (1/2 : ℝ) ^ (A+1) := by
  obtain ⟨hx,hsx⟩ := discRowControl ctrl hD τ σ Q label x rx
  obtain ⟨hy,hsy⟩ := discRowControl ctrl hD τ σ 0 label y ry
  have ht' : σ.toRingHom ((x.1.val : F)/N) = (x.1.val : L)/N := by
    rw [map_div₀, map_natCast, map_natCast]
  refine discLetterTransfer h C Q label D q A J x y σ.toRingHom v ultra hd hd1 (le_max_left 1 H)
    hx hy hxy (by rw [ht']; exact ht) hv
    (fun r t m => (((hsy r).choose_spec t).1 m).trans (le_max_right 1 H)) hq ?_ j hj
  rw [ht']
  exact discOffsetSeries h E C D σ ep Q label x y hx hy hxy _ v zero marked fixed
    hd ht hv add hsx hsy

end Q484.Local
