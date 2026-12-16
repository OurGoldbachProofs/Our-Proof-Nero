import Q484.MixedFull.ActualSampleBox
import Q484.ChartPhysical.DivisionWave
import Q484.MixedFull.DivisionNode

namespace Q484.Mixed
open Q484.ChartPhysical Q484.Local Q484.Main Q484.Readout Q484.Stopping
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.CompareFull Q484.TraceNext
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical Fin.CommRing Matrix
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n k m ℓ H bits : ℕ} [NeZero (m^k)] {F L Vars : Type} [Field F] [Field L]
  [Algebra L F] [Algebra L ℂ] [Fintype Vars]
local notation "N" => (m^k)
local notation "A" => FullGrid (Fin n) N
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "J" => jetOrder m
local notation "R" => (smoothR m)
local notation "A₀" => JetIndex d J × G
local notation "I₀" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A
local notation "Reg" => (Fin k × Fin ⌈(X m)^3⌉₊)

theorem actualNode (φ : F →ₐ[L] ℂ) (x : Vars → ℤ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (power : ℕ) (P E accuracy C : ℝ)
    (hl : 0 < ℓ) (hr : 0 < ⌊R⌋₊) (hn : ℓ * ⌊R⌋₊ ^ 40 ≤ N) (hm : ℓ ≤ m^2)
    (p : (Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)) (s : A ≃+ A)
    (raw : Reg × BoundedFrequency d m → Matrix Y Y (MvPolynomial Vars F))
    (bad : Finset A) (hb : bad.card * ⌊R⌋₊^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hε : (Fintype.card (JetIndex d J × Multiplicative A):ℝ)*(1/2:ℝ)^bits ≤
      (2:ℝ)^(-(P*R^(max (E+3) accuracy + 4))))
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(P*R^C))
    (htube : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N y)) Ωᶜ) :
    let M := fun _ : Fin k =>
      (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
    (∃ V : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ t, V t * M t = 1) ∧
      (∀ j, ‖algebraMap L ℂ (MvPolynomial.eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)) →
    (∀ (r : Reg) (w : BoundedFrequency d m),
      ∃ (f : (Fin d → ℂ) → ℂ) (a : Multiplicative A → (Fin d → ℕ) → F),
      (raw (r,w)).map (MvPolynomial.eval (fun j => (x j : F))) =
        shiftedJet (jetIndices d J) (globalJetOrder (Multiplicative A) d J) 1 a ∧
      retainedJets Ω η ℓ H bits J (symbolDirections (M r.1)) f ∧
      ∀ y : Multiplicative A, nodeCenterPerm p.toEquiv y.toAdd ∉ bad →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        φ (a y i) = holoMultiDeriv (symbolDirections (M r.1)) i f
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p.toEquiv y.toAdd)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ)) →
    let e := divisionGridEquiv n N
    let left := fun (r : Reg) (w : BoundedFrequency d m) =>
      (waveShear (nodePerm d J e s.toEquiv) (pullNode e (raw (r,w)))).map
        (MvPolynomial.eval (fun a => (x a : F)))
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (V : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ t, V t * M t = 1) ∧
      (∀ j, ‖algebraMap L ℂ (MvPolynomial.eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ (r : Reg) (u : BoundedFrequency d m),
      let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency («N» := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊R⌋₊ x ≠ frequencyBox ℓ ⌊R⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊R⌋₊^31 ≤ (2*d+2) * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*R^(max (E+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*R^C)) := by
  intro M bounds rows e left
  obtain ⟨V,hVM,hh,hM,hV⟩ := bounds
  obtain ⟨g,hg⟩ := divisionWave p s
  refine ⟨g,V,hVM,hh,hM,hV,?_⟩
  intro r u
  exact actualSampleBox φ.toRingHom (fun j => (x j : F)) (M r.1) (V r.1) (hVM r.1)
    hl hr hn hm p.toEquiv s.toEquiv g hg (raw (r,u)) bad hb hε hW htube (rows r u)

end Q484.Mixed
