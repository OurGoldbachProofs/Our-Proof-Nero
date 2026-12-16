import Q484.ChartPhysical.SignedHeight
import Q484.ChartPhysical.Order
import Q484.MixedFull.DivisionNode
import Q484.MixedFull.NodeBudget
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Mixed
open Q484.ChartPhysical Q484.CompareFull Q484.TraceNext Q484.MovingCompare
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping
open scoped Matrix Fin.CommRing
variable {F : Type} [Field F] [Algebra K F] {n m k D d₀ a₀ degree e₁ e₂ b : ℕ}
    [NeZero (m^k)] {B E₀ accuracy : ℝ} {σ : Type} [Fintype σ]
local notation "N" => (m^k)
local notation "l" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "Gr" => FullGrid (Fin n) N
local notation "J" => jetOrder m
local notation "R" => (smoothR m)
local notation "prec₀" => (precision (exponent l k) m D)
local notation "T₀" => (max (E₀+3) accuracy + 4)
local notation "s₀" => (((d₀+6:ℕ):ℝ) + 1)
local notation "mass" => ⌈prec₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
local notation "bits₀" => ⌈prec₀ * R ^ (s₀ + T₀ + (k:ℝ) + 70)⌉₊
local notation "width" => ⌈prec₀ * R ^ (s₀ + T₀ + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊

theorem signedRows
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (signed : SignedGrid (E := E) exp e t C m D k (exponent l k) d₀ k a₀ degree B e₁ e₂ b T₀)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (ψ : F →ₐ[K] ℂ) (hi : Function.Injective label)
    (z : Fin n → ℤ) (hz : ∀ i, (z i).natAbs ≤ m^a₀)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j))
    (hB : ∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B)
    (hd : ∀ i j, (nodeField (F := F) P i j).totalDegree ≤ degree)
    {W : Type} (q : W → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : W → ℕ)
    (hq : ∀ w, simplexMass (MvPolynomial.map ψ.toRingHom (q w)) ≤ (2:ℝ)^(prec₀ * R^d₀))
    (hdeg : ∀ w, ((q w).totalDegree : ℝ) ≤ prec₀ * R^d₀)
    (hcut : ∀ w, (cut w : ℝ) ≤ prec₀ * R^d₀) :
    let v := symbolDirections (shiftBasisMatrix (flattenShift n) e t (t.symm (fun i => (z i : ℂ))))
    let ord := fun x : JetIndex l J × Multiplicative Gr => (x.2.toAdd, (globalJetOrder (Multiplicative Gr) l J x).2)
    let raw := fun w => (((polyGridJet (jetIndices l J) (discLetter (flattenShift n) C label
      ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n)) Δ (q w) (cut w) J)).map
        zeroSpecialize).submatrix ord ord)
    ∃ (bad : Finset Gr) (S : Set (Fin l → ℝ)) (p : (Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)),
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card Gr ∧
      (∀ x ∉ bad, 3 * (8 * (R ^ b)⁻¹) ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
      0 < width ∧ 0 < ⌊R⌋₊ ∧ width * ⌊R⌋₊ ^ 40 ≤ N ∧ width ≤ m ^ 2 ∧
      ∀ w, ∃ (f : (Fin l → ℂ) → ℂ) (a : Multiplicative Gr → (Fin l → ℕ) → F),
      (raw w).map (MvPolynomial.eval (fun j => (z j : F))) =
        shiftedJet (jetIndices l J) (globalJetOrder (Multiplicative Gr) l J) 1 a ∧
      retainedJets S (8 * (R ^ b)⁻¹) width mass bits₀ J v f ∧
      ∀ y : Multiplicative Gr, nodeCenterPerm p.toEquiv y.toAdd ∉ bad →
        ∀ i : Fin l → ℕ, (∑ j, i j) ≤ J →
        ψ (a y i) = holoMultiDeriv v i f
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p.toEquiv y.toAdd)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ) := by
  intro v ord raw
  obtain ⟨_,_,_,run⟩ := signed
  obtain ⟨bad,S,hbad,htube,hl,hr,hn,hm,all⟩ := @run inferInstance
  obtain ⟨p,_,row⟩ := all label ψ hi
  have hz' (i : Fin n) : |(z i : ℝ)| ≤ (m:ℝ)^a₀ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hz i
  obtain ⟨_,_,_,_,_,go⟩ := row z hz'
  refine ⟨bad,S,p,hbad,htube,hl,hr,hn,hm,?_⟩
  intro w
  exact go Δ hΔ P hP (q w) (cut w) J (paper_order_le m k) hB hd (hq w) le_rfl
    (hcut w) (hdeg w) le_rfl

end Q484.Mixed
