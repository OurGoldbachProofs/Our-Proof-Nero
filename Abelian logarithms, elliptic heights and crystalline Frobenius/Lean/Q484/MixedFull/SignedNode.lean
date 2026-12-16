import Q484.MixedFull.SignedRows
import Q484.MixedFull.NodeDirection
import Q484.MixedFull.ActualNode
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
open Q484.Stopping Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Corners Q484.Compression Q484.General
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


local notation "Reg" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊)
local notation "Pairs" => (Reg × BoundedFrequency l m)
local notation "G" => Multiplicative (Fin l → ZMod N)
local notation "A₀" => JetIndex l J × G
local notation "I₀" => JetIndex l J × (Fin l → Fin N)
variable [NumberField K]
theorem signedNode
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
    (q : Pairs → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : Pairs → ℕ)
    (hq : ∀ w, simplexMass (MvPolynomial.map ψ.toRingHom (q w)) ≤ (2:ℝ)^(prec₀ * R^d₀))
    (hdeg : ∀ w, ((q w).totalDegree : ℝ) ≤ prec₀ * R^d₀)
    (hcut : ∀ w, (cut w : ℝ) ≤ prec₀ * R^d₀)
    (tensor : (Fin k → Fin l) → MvPolynomial (Fin n) K) (s : Gr ≃+ Gr)
    (power : ℕ) (C₀ : ℝ)
    (hε : (Fintype.card (JetIndex l J × Multiplicative Gr):ℝ)*(1/2:ℝ)^bits₀ ≤
      (2:ℝ)^(-(prec₀*R^T₀)))
    (hW : (2*(m:ℝ)^2+1)^l * 2^mass ≤ (2:ℝ)^(prec₀*R^C₀)) :
    let M := fun _ : Fin k => (actualTangent (flattenShift n) e t *
      (actualNodeMatrix K (flattenShift n)).map
        (eval₂Hom (algebraMap K ℂ) (fun a => (z a : ℂ))))ᵀ
    (∃ V : Fin k → Matrix (Fin l) (Fin l) ℂ,
      (∀ i, V i * M i = 1) ∧
      (∀ j, ‖algebraMap K ℂ (eval (fun a => (z a : K)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
      (∀ i a b, ‖M i a b‖ ≤ (m:ℝ)^power) ∧ (∀ i a b, ‖V i a b‖ ≤ (m:ℝ)^power)) →
    let ord := fun x : JetIndex l J × Multiplicative Gr => (x.2.toAdd, (globalJetOrder (Multiplicative Gr) l J x).2)
    let raw := fun w => (((polyGridJet (jetIndices l J) (discLetter (flattenShift n) C label
      ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n)) Δ (q w) (cut w) J)).map
        zeroSpecialize).submatrix ord ord)
    let equiv := divisionGridEquiv n N
    let left := fun (r : Reg) (w : BoundedFrequency l m) =>
      (waveShear (nodePerm l J equiv s.toEquiv) (pullNode equiv (raw (r,w)))).map
        (MvPolynomial.eval (fun a => (z a : F)))
    ∃ (g : (Matrix (Fin l) (Fin l) (ZMod N))ˣ) (V : Fin k → Matrix (Fin l) (Fin l) ℂ),
      (∀ t, V t * M t = 1) ∧
      (∀ j, ‖algebraMap K ℂ (MvPolynomial.eval (fun a => (z a : K)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ (r : Reg) (u : BoundedFrequency l m),
      let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency («N» := N) (fun i : JetIndex l J => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map ψ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox width ⌊R⌋₊ x ≠ frequencyBox width ⌊R⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊R⌋₊^31 ≤ (2*l+2) * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(prec₀*R^T₀)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(prec₀*R^C₀)) := by
  intro M bounds ord raw equiv left
  obtain ⟨bad,S,p,hb,ht,hl,hr,hn,hm,rows⟩ := signedRows (E₀ := E₀) (accuracy := accuracy)
    exp e t C signed label ψ hi z hz Δ hΔ P hP hB hd q cut hq hdeg hcut
  refine actualNode ψ z tensor (actualNodeMatrix K (flattenShift n))
    (actualTangent (flattenShift n) e t) power prec₀ E₀ accuracy C₀ hl hr hn hm p s raw
    bad hb hε hW ht bounds ?_
  intro r w
  have row := rows (r,w)
  rw [shiftBasis_actual K] at row
  exact row

end Q484.Mixed
