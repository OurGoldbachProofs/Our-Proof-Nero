import Q484.Readout.GridCenters
import Q484.ChartFull.TubeSites
import Q484.Readout.MarkedTotalChart

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.ChartFull
open Q484.Readout Q484.FourierCut Q484.Tubes
open Q484.Geometry Q484.Spread Q484.Arch Q484.TangentBase Q484.Projection Q484.Projection.ProjectiveChart
open Q484.Main Q484.Scales Q484.PositiveSection MvPolynomial
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

def outsideTubes {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx] {n m N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin m) K) (i : Fin m)
    (g : A.variety.left ⟶ space Idx K) (j : Idx) (eps : ℝ) (x : FullGrid (Fin n) N) : Prop :=
  let d := Fintype.card (Fin 1 × Letter (Fin n))
  let lift := fun a => gridComplexLift e t u (0 : Fin 1) a
  let point := fun a (y : Fin d → ℝ) => exp (t.symm (lift a (complexify y)))
  let F := fun a (o : Fin 2) (y : Fin d → ℝ) =>
    if o = 0 then projectiveNorm (projectPoint E f (point a y)) i
    else projectiveNorm (projectPoint E g (point a y)) j
  ∀ a o, let v := Q484.FourierCut.gridPoint (flattenOne n N x)
         eps < Metric.infDist v (siteDomain eps (fun _ : Fin 1 => {y | F a o y < eps}))ᶜ ∧
         eps ≤ F a o v

theorem gridCentersPower {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {Idx BIdx CIdx : Type} [Fintype Idx] [Fintype BIdx] [Fintype CIdx]
    {n m : ℕ} {base : fieldSource K ⟶ E.total}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hsurj : Function.Surjective exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (c : E.parameters (Fin n)) (good : chartGood c)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin m) K) (i : Fin m)
    (q : poly K i →ₐ[K] Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hq : ∀ r, q r = f.app (U K i) (chartEquiv K i r))
    (hU : IsAffineOpen (f ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (g : A.variety.left ⟶ space Idx K) (j : Idx)
    (hg : g ⁻¹ᵁ U K j = A.variety.left.basicOpen δ)
    (s : (f ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (f ⁻¹ᵁ U K i).ι)
    (p : BIdx → Γ(A.variety.left, f ⁻¹ᵁ U K i)) (w : CIdx → Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {M D : ℕ → ℕ} (h : PaperScale M D) {k : ℕ} (hk : 0 < k) (A₀ : ℕ) :
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let t := baseCoordinates ℂ c good
    ∃ (B T : ℝ) (r : ℕ), 1 ≤ B ∧ 1 ≤ T ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := M l ^ k
      let eta := (smoothR (M l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (M l)⌋₊ ^ A₀ ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x, x ∉ bad ↔ outsideTubes (E := E) exp e t u f i g j (8*eta) x) ∧
        ∀ x ∉ bad,
          let y := fun a v => exp (t.symm (gridLog e t u x a)) + exp (t.symm v)
          (∀ a (v : Fin n → ℂ), ‖v‖ < eta / T →
            ∃ hy : (y a v).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
              4 * eta ≤ ‖frame (fun l => q (X l))
                (ambientEval (f ⁻¹ᵁ U K i) ((y a v).toMul ≫ E.projection)
                  (A.variety.left.basicOpen_le δ hy))‖) ∧
          (∀ a z, ‖sectionAt C (C.coord z) (y a 0)‖ ≤ B * ((8 * eta) ^ r)⁻¹) := by
  classical
  intro C t
  have hδ : A.variety.left.basicOpen δ ≠ ⊥ := by
    have hmem : E.projection.left (pointSupport E.total base) ∈ A.variety.left.basicOpen δ := hx
    exact fun he => by rw [he] at hmem; exact hmem
  have hi : f ⁻¹ᵁ U K i ≠ ⊥ := fun hf =>
    hδ (bot_unique ((A.variety.left.basicOpen_le δ).trans hf.le))
  have hj : g ⁻¹ᵁ U K j ≠ ⊥ := by rw [hg]; exact hδ
  have hC : (E.projection.left ≫ g) ⁻¹ᵁ U K j ≤ C.U := by
    change E.projection.left ⁻¹ᵁ (g ⁻¹ᵁ U K j) ≤ C.U
    rw [hg]

  let d := Fintype.card (Fin 1 × Letter (Fin n))
  have hd : 0 < d := by unfold d; rw [flattenOne_dim]; omega
  let lift := fun a => gridComplexLift e t u (0 : Fin 1) a
  let point := fun a (y : Fin d → ℝ) => exp (t.symm (lift a (complexify y)))
  let F := fun a (o : Fin 2) (y : Fin d → ℝ) =>
    if o = 0 then projectiveNorm (projectPoint E f (point a y)) i
    else projectiveNorm (projectPoint E g (point a y)) j
  have sites := paired_sites F (by
    intro a o
    have onto := gridComplexLift_surjective e t u (0 : Fin 1) a
    by_cases ho : o = 0
    · simp only [F, ite_eq_left ho]
      exact lift_projective_count hexp hsurj t hd _ onto f i hi
    · simp only [F, ite_eq_right ho]
      exact lift_projective_count hexp hsurj t hd _ onto g j hj) h hk A₀
  obtain ⟨T,hT,frameBound⟩ := Q484.Tubes.grid_frame hexp e t u f i q hq δ g j hg
  choose B r hB bound using fun a =>
    projective_grid_center e t u C hexp (E.projection.left ≫ g) j hC a
  obtain ⟨B₀,hB₀⟩ := (Set.finite_range B).bddAbove
  obtain ⟨r₀,hr₀⟩ := (Set.finite_range r).bddAbove
  have upper (a) : B a ≤ B₀ := hB₀ (Set.mem_range_self a)
  have one := (hB none).trans (upper none)
  refine ⟨B₀,T,r₀,one,hT,?_⟩
  filter_upwards [sites] with b hb
  filter_upwards [hb] with l hl
  intro N eta
  obtain ⟨hn,hpos,hle,goodRows⟩ := hl
  change 0 < 8 * eta at hpos
  change 8 * eta ≤ 1 at hle
  have he : 0 < eta := by linarith
  refine ⟨hn,he,hle,?_⟩
  intro inst
  obtain ⟨bad,hcard,hrow⟩ := goodRows
  let goodRow := outsideTubes (E := E) exp e t u f i g j (8*eta) (N := N)
  let excluded := Finset.univ.filter (fun x => ¬goodRow x)
  have hexact (x) : x ∉ excluded ↔ goodRow x := by simp [excluded]
  have hsub : excluded ⊆ bad := by
    intro x hx'
    by_contra hx''
    exact (hexact x).mpr (hrow x hx'') hx'
  refine ⟨excluded,(Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
    (hcard.trans (by rw [two_mul]; exact Nat.le_add_right _ _)),hexact,?_⟩
  intro x hx' y
  have hsite : ∀ a o, let v := Q484.FourierCut.gridPoint (flattenOne n N x);
                        8 * eta < Metric.infDist v (siteDomain (8 * eta)
                          (fun _ : Fin 1 => {y | F a o y < 8 * eta}))ᶜ ∧
                        8 * eta ≤ F a o v := (hexact x).mp hx'
  have eval (a : Option (Fin n)) :
      point a (Q484.FourierCut.gridPoint (flattenOne n (M l ^ k) x)) = exp (t.symm (gridLog e t u x a)) := by
    exact congrArg (fun z => exp (t.symm z))
      (gridComplexLift_gridPoint e t u (fun _ : Fin 1 => x) 0 a)
  constructor
  · intro a
    have hf := (hsite a 0).2
    have hg' := (hsite a 1).2
    simp only [F, ite_true] at hf
    simp only [F, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hg'
    rw [eval] at hf hg'
    exact frameBound x a eta he (by linarith) hf hg'
  · intro a z
    have away := (hsite a 1).1
    simp only [F, show (1 : Fin 2) ≠ 0 by decide, ite_false] at away
    refine (bound a (8 * eta) (8 * eta) hpos hpos hle x away z).trans ?_
    refine mul_le_mul (upper a) ?_ (by positivity) (zero_le_one.trans one)
    rw [← one_div, ← one_div ((8 * eta) ^ r₀)]
    exact one_div_le_one_div_of_le (pow_pos hpos _)
      (pow_le_pow_of_le_one hpos.le hle (hr₀ (Set.mem_range_self a)))

end Q484.ChartFull




