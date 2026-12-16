import Q484.Local.DiscTransfer
import Q484.Local.DiscLetter
import Q484.Local.DiscCoordinateEval
import Q484.Local.DiscCoordinates
import Q484.Local.DiscLetterGauss

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 1400000 in
theorem discLetterTransfer {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ) (x y : FullGrid (Fin n) N) (σ : F →+* L) (v : Fin n → L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {δ H M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H)
    (hx : chartKeep C Q label x) (hy : chartKeep C 0 label y)
    (hxy : x.1 = y.1) (ht : ‖σ ((x.1.val : F) / N)‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (hb : ∀ (r : Option (Fin n)) (t : ρ) (m : Fin n → ℕ),
      ‖σ (sectionJet C D (gridBlock 0 label y r) (hy r) (C.coord t) m)‖ *
        δ ^ (∑ u, m u) ≤ H)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (hs : ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 → ∀ r t, ∃ z : L,
      HasSum (fun k => σ (sectionJet C D (gridBlock Q label x r)
        (hx r) (C.coord t) k) * ∏ u, ξ (shiftBlock h r u) ^ k u) z ∧
      HasSum (fun k => σ (sectionJet C D (gridBlock 0 label y r)
        (hy r) (C.coord t) k) * ∏ u, (ξ + discOffset h (σ ((x.1.val : F) / N)) v)
          (shiftBlock h r u) ^ k u) z)
    (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    ‖eval (discParameter v) (MvPolynomial.map σ (discLetter h C label
      (h.symm (.inl ())) (shiftBlock h) D q A J y j)) -
      σ (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) j)‖ ≤
      M * H ^ q.totalDegree / δ ^ J * (1/2 : ℝ) ^ (A+1) := by
  have ht' : ‖σ ((y.1.val : F) / N)‖ ≤ 1 := by rw [← hxy]; exact ht
  have hc := letterCoordinates_gauss C 0 label (h.symm (.inl ())) (shiftBlock h)
    D y σ hd.le hd1 hH ht' (fun _ => hb)
  have hp := discLetterGauss σ ultra q _ hd.le hH hc hq
  rw [discLetter, if_pos hy, discJet_map, ← hxy]
  refine discTransfer h _ v _ (σ ∘ letterCoeff q (letterCoordinates C Q label
    (h.symm (.inl ())) (shiftBlock h) D x)) j ultra A J hj hd hd1 ht hv hp
    (half_pos hd) ?_
  intro ξ hξ
  choose z hz using hs ξ hξ
  let Z := Sum.elim (fun _ : Unit => σ ((x.1.val : F) / N) + ξ (h.symm (.inl ())))
    (fun r : Option (Fin n) × ρ => z r.1 r.2)
  exact ⟨_, discCoordinateEval h C label D σ q Z Q 0 x y hx hy hxy ξ v rfl
    (fun r t => (hz r t).1) (fun r t => (hz r t).2)⟩

end Q484.Local
