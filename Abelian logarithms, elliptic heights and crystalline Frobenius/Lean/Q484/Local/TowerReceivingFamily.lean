import Q484.Main.SampledTower
import Q484.Local.ScaledReceivingFamily
import Q484.Local.TowerNorm
import Q484.Main.TowerInput
import Q484.Main.ReceivingSelection
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Main IsDedekindDomain
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


theorem towerReceivingFamily (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (hscale : PaperScale m aux)
    [IsAlgClosed L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (sample : towerSampling (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux) :
    let t := baseCoordinates ℂ params good
    ∃ cₚ e₀ : ℕ, B ≤ (p : ℝ)^e₀ ∧
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (m j)
    ∀ (α F₀ : ℝ) (l d₀ : ℕ), 0 ≤ α → (0 < α ∨ 42 ≤ d₀) → 1 ≤ F₀ →
    b ≤ d₀ → b*r₃+1 ≤ d₀ → b*c ≤ d₀ → b*a₂ ≤ d₀ → b*a₁ ≤ d₀ →
    let M₂ := fun j => ⌈precision α (m j) (aux j) * R j ^ ((d₀+1 : ℕ) : ℝ)⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := m j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    letI : NumberField (D j) := towerNumberField K (D j)
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hi : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hf : ∀ g : D j ≃ₐ[K] D j, g • (N • Q j) = N • Q j),
      levelSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r (Q j) (label j) hi ho hf bad ∧
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin n) (m j ^ k)) (j₀ : Option (Fin n)) (z : Fin n → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + exp (t.symm z) =
        exp (t.symm (gridLog period t mark (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) ∧
      (¬p ∣ N →
      let L₀ := F₀ * precision α (m j) (aux j)
      let M := M₂ j
      let deg := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
      let bits := deg * (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + (b*r₃+1) * ⌈Real.logb 2 (R j)⌉₊) + 1 + M/2 + 1
      let mass := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    ∃ discard : ↥(primesOverFinset place (𝓞 (D j))) → Finset (FullGrid (Fin n) N),
    (∀ v, (discard v).card * N^2 ≤ ((n+1)*(2*cₚ)) * Nat.card (FullGrid (Fin n) N)) ∧
    ∀ (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 (D j))) (weight : FullGrid (Fin n) N → InfinitePlace (D j) → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, Q484.Local.maximalRow C (Q j) (label j) x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace (D j)), rowHeight C (Q j) (label j) x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C (Q j) (label j) x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → ((D j) →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params good (Q j) (label j) e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C (Q j) (label j) x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C (Q j) (label j) x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C (Q j) (label j) x → ∀ (ψ : (D j) →+* ℂ) (v : Fin l → ℂ) j₀ u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock (Q j) (label j) x j₀) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j₀ l)) w → z x ψ v (.inr (j₀,u)) = w) ∧
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {F Y : Type} [Fintype Y] [DecidableEq Y]
        (J : ℕ) (_ : J ≤ jetOrder (m j)) (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S)
        (imagRoot : K) (_ : τ (algebraMap K (D j) imagRoot) = Complex.I)
        (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin n) → Fin n → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ U : F → Matrix Y Y (D j),
          (∀ w, jetPresentation S idx 1 (algebraMap K (D j) imagRoot) bits deg rad z (U w) ∧
            (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits deg a b₀ J) (U w y x)) ∧
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (U w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm (label j) hi ho (Q j) hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
          (∀ v w y, (idx y).1 ∉ discard v → ∀ x,
            ‖algebraMap (D j) (receiveField (D j) p place v) (U w y x)‖ ≤ (((p : ℝ)^e₀)^deg * ((((p : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits)) ∧
          (∀ v w (test : Matrix Y Y (receiveField (D j) p place v)) (R : ℝ), 0 ≤ R →
            (∀ y x, ‖test x y‖ ≤ R) → (∀ y, (idx y).1 ∈ discard v → ∀ x, test x y = 0) →
            ‖((U w).map (algebraMap (D j) (receiveField (D j) p place v)) * test).trace‖ ≤
              (((p : ℝ)^e₀)^deg * ((((p : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits) * R) ∧
          (∀ x, jointEnvelope (K := (D j))
            (fun q => ∃ w y z, (idx y).1 = x ∧ U w y z = q)
            (letterCost bits deg a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
              m₀ mass L₀ r M₁ (H * (1 + Real.log N) + Real.log N) (H * (1 + Real.log N)))) ∧
          ∀ w (ψ : (D j) →+* ℂ) y x, ‖ψ (U w y x)‖ ≤
      (((deg : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (mass * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
      ((rowHeight C (Q j) (label j) (idx y).1 ψ * 2 ^ n)^deg / rad (idx y).1 ψ ^ J)) := by
  intro t
  obtain ⟨cₚ,D₀,d,P,Q₀,u,hP,hQ₀,hu,H,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := sample
  obtain ⟨e₀,he⟩ := pow_unbounded_of_one_lt B
    (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨cₚ,e₀,he.le,D₀,d,P,Q₀,u,hP,hQ₀,hu,H,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [choose] with b hchoose
  intro R α F₀ l d₀ hα hd₀ hF hbd hw hc h₂ h₁ M₂
  obtain ⟨C₂,hC₂,run⟩ := hchoose α ((d₀+1 : ℕ) : ℝ) hα (by positivity)
  refine ⟨C₂,hC₂,?_⟩
  have scaled := scaledReceivingFamily C params good period mark p place e₀ ((n+1)*(2*cₚ))
    D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ m aux α F₀ l b (b*r₃+1) d₀ ((b*r₃+1)*m₀+b+2)
    hscale hα hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb hM hbd hw hc h₂ h₁
  filter_upwards [run,scaled] with j hj hs
  obtain ⟨hr,hr',hW,hN,hη,hη',levels⟩ := hj
  refine ⟨hr,hr',hW,hN,hη,hη',?_⟩
  intro hN'
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,div,hi,ho,hf,level,tube,recv⟩ := levels
  refine ⟨bad,hbad,div,hi,ho,hf,level,tube,?_⟩
  intro hnp
  obtain ⟨σ,_,_,rows⟩ := towerNorm E eₚ v C B cₚ (Q j) (label j) p hn place heq recv
  refine hs (Ω := Ω) (Q j) (label j) hi ho hf bad level hnp ?_ hr hr'
  intro w
  obtain ⟨shift,S,hS,_,_,hrow⟩ := rows w
  refine ⟨S,hS,?_⟩
  intro x hx
  obtain ⟨hk,hval⟩ := hrow x hx
  exact ⟨hk,fun j₀ a => (hval j₀ a).trans he.le⟩

end Q484.Local
