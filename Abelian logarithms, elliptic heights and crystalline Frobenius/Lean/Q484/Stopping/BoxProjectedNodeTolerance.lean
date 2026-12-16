import Q484.Tensor.BoxProjectedNodeBounds
import Q484.Stopping.TargetTolerance
namespace Q484.Tensor
open Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression

open Filter

theorem box_projected_node_tolerance {Γ : Type} [Nonempty Γ]
    (system : Γ → WholePlane (finiteHullExtension Q484.Tensor.δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : productComparison system) {ι : Type} [Fintype ι] [DecidableEq ι]
    {k₁ b : ℕ} {τ₀ : ℂ} {U₀ : Matrix ι ι ℂ} {v₀ : ι → ℂ}
    {p : ℕ} {stage auxSeq : ℕ → ℕ} (hk : 2 ≤ k₁) (hb₀ : 0 < b)
    (hs : ∀ᶠ j in atTop, SelectedAt k₁ τ₀ U₀ v₀ p (100*b*k₁) b j (stage j) (auxSeq j))
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 10 ≤ E₁)
    (fieldC : ℝ) (fieldE c : ℕ)
    (C₁ c₁ z₁ : ℝ) (γ : Type) [Fintype γ] (hc₁ : 0 < c₁) (hzhigh : 42 ≤ z₁) (hE₂ : 3*z₁ ≤ E₀) :
    ∀ᶠ j in atTop,
    let κ := Fin k₁ → Letter ι
    let e : κ := fun _ => Sum.inl ()
    let h := sample k₁ τ₀ U₀ v₀
    let a := 1/((100*b*k₁:ℕ):ℝ)
    let η := (1:ℝ)/2
    let eqns := stageSystem k₁ τ₀ U₀ v₀ b (level (100*b*k₁) b) (cutoff (100*b*k₁)) j (stage j)
    let y := window (100*b*k₁) j (stage j)
    let r := Scales.count (100*b*k₁) j (stage j)
    let pool := primeWindowSet y
    let m₂ := sampledIndex eqns pool (auxSeq j)
    let D := y^r
    let modulus := m₂^k₁
    let k₃ := k₁ * (⌈(Q484.Scales.X m₂)^3⌉₊ * Fintype.card γ)
    let s₁ := gridS k₁ m₂
    let m₁ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k₁
    let J₂ := jetOrder m₂
    let W := (m₂:ℝ)*smoothR m₂^(E₀+1)
    let L₀ := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k₁

    ∃ (w : ℕ) (A : Matrix κ (Fin w) ℤ) (B₀ : Matrix (Fin w) κ ℤ),
    0 < w ∧ w ≤ b ∧ B₀ * A = 1 ∧
    (∀ i y, |A y i| ≤ (2:ℤ)^r) ∧
    Submodule.span ℤ (Set.range A.col) = integralSolutions eqns ∧
    equationSpace ℚ eqns = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
    ∀ (enum : Fin b ≃ κ),
    let basis := fun i t => A (enum t) i
    let f := ColumnMap modulus A
    ∀ {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

    [NeZero modulus] (haux : auxSeq j ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (fw : Q484.Local.complexBallApproximation K)

    {d H₁ : ℕ} {σ₁ W₂ κ₁ : Type}
    [Fintype σ₁] [DecidableEq σ₁]
    [Fintype W₂] [DecidableEq W₂] [Fintype κ₁] [DecidableEq κ₁]
    {W₃ κ₃ : Type} [Fintype W₃] [DecidableEq W₃] [Fintype κ₃] [DecidableEq κ₃]
    (hcard : Fintype.card W₃ * modulus ^ k₃ = Fintype.card W₂ * modulus ^ k₁)

    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin modulus) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))

    (S₀ : AddSubgroup (κ → ZMod modulus)) [Fintype S₀]
    (hsame : S₀ = samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l)))
    (coord : Fin m₁ ≃ ↥full × κ)
    (rest : Fin (m₁*s₁) × Bool → W₂ → (Fin k₁ → κ₁) → (↥full → (Multiplicative S₀)) → ℂ × (σ₁ → ℂ))
    (β : Fin (m₁*s₁) × Bool → W₂ → Fin k₁ → κ₁ → ℂ)
    {X : Type} [Fintype X] [DecidableEq X]

    [Nonempty (sliceData H₁ m₁ modulus s₁)]
    (e₁ : X ≃ Fin H₁ × (↥full → Fin m₂ × (Multiplicative S₀)))

    (hfield : (Module.finrank ℚ K : ℝ) + Q484.Division.rootDiscr K ≤ fieldC * (m₂:ℝ)^fieldE)

    (hκ : k₁ * Fintype.card κ ≤ c) (hfull : full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k₁)
    (hrest : (fullᶜ).card ≤ c*(L₀-full.card)) (hW₂ : Fintype.card W₂ ≤ m₂^(c*(L₀-full.card)))

    (U₂ V₂ : Fin (m₁*s₁) × Bool → Matrix (Fin H₁) (Fin H₁) ℂ) (huv : ∀ t, U₂ t * V₂ t = 1) (hvu : ∀ t, V₂ t * U₂ t = 1)
    (Z₁ : Fin (m₁*s₁) × Bool → (Fin k₁ → ℤ) → Matrix X X K)
    (Z₂ : (Fin (m₁*s₁) × Bool) → Finset (Fin k₁) → Matrix X X K)
    (JL JR : Ideal (𝓞 K)) (BL BR : ℝ) (hJL : JL ≠ ⊥) (hJR : JR ≠ ⊥) (hB₀ : 0 ≤ max BL BR)
    (hz₁ : ∀ t (v : Fin k₁ → ℤ), (∀ j, (v j).natAbs ≤ m₂) → ∀ x y, IdealClears JL (Z₁ t v x y))
    (hz₂ : ∀ t l x y, IdealClears JR (Z₂ t l x y))
    (hs₁ : ∀ t (v : Fin k₁ → ℤ), (∀ j, (v j).natAbs ≤ m₂) →
      ∀ (σ : K →+* ℂ) x y, ‖σ (Z₁ t v x y)‖ ≤ BL)
    (hs₂ : ∀ t l (σ : K →+* ℂ) x y, ‖σ (Z₂ t l x y)‖ ≤ BR)
    (hnorm : ((k₁ * (3 * 2^k₁) : ℕ) : ℝ) * (normalizedLogNorm JL + normalizedLogNorm JR) ≤ W * Real.log 2)

    (hlevel : max BL BR ≤ (2:ℝ)^((m₂:ℝ)*smoothR m₂^E₀))
    (data : Fin d ≃ sliceData H₁ m₁ modulus s₁)
    (r₂ : ℕ) (B₃ δ₂ : ℝ) (hB₃ : 1 ≤ B₃) (hδ₂ : 0 ≤ δ₂)
    (hbase : B₃ ≤ (2:ℝ)^((m₂:ℝ)*smoothR m₂^C₀))
    (hround : δ₂ ≤ (2:ℝ)^(-(m₂:ℝ)*smoothR m₂^T₀)),
    let b₁ := (2:ℝ)^((m₂:ℝ)*smoothR m₂^(2*(z₁+1)+1))
    let tol := (2:ℝ)^(-3*precision a m₂ D)
    let α := tol + tol
    let v := fun (r : ↥full) (g : Multiplicative S₀) (p : Fin m₁) =>
      if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (r : ↥full) (p : Fin m₁) => if (coord p).1 = r then h (coord p).2 else 0
    let Ξ := (Fin (m₁*s₁) × Bool) × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))
    let encode := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => (t,l)
    let Z := fun tl : Ξ => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S₀)) W₂) idx
    let C := fun t => passiveTransport e₁ e₀ (U₂ t)
    let R := fun t => passiveTransport e₀ e₁ (V₂ t)
    let q := fun t : Fin (m₁*s₁) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (β t) (key (gridActive t))
    let P₀ := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => C t * selectionAlphabet modulus Finset.univ (q t)
      (spectatorAction W₂ (labelAction full m₂ J₂)) l * R t


    (r₂:ℝ) / Fintype.card X ≤ (smoothR m₂^18)⁻¹ →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P₀ t l i j‖ ≤ B₃) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix X X ℂ,
      (Z (encode t l)).map τ = P₀ t l + L + E ∧ L.rank ≤ r₂ ∧ ∀ i j, ‖E i j‖ ≤ δ₂) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      (S₀.map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)


    let R₀ := smoothR m₂
    Fintype.card κ₃ ≤ Fintype.card ↥(allSelections (Fin k₁) (Fin ⌈(Q484.Scales.X m₂)^3⌉₊ × γ)) →

    (∀ g, g ≠ 1 → good g →
      let Sg := S₀.map (act g).toAddEquiv.toAddMonoidHom
      let T₀ := (Sg ⊓ f.range).comap Sg.subtype
      let d₀ := (Sg ⊔ f.range).index
      let c₀ := Nat.card (Sg ⧸ T₀)
      Sg.index = m₂ → FrequencyBudget Sg f.range (y^r) → y^r ≤ d₀ →
      ∃ (q₀ : Fin w → ℕ) (hq : ∀ i, NeZero (modulus * q₀ i)),
      letI := hq
      ∃ (u : BoxInputs Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ modulus full q₀) (err : ℕ),
      ∃ (lengths : Fin k₁ → ℕ) (widths : ↥full → Fin w → ℕ) (P : ℝ),
      q₀ = sideMultiplier (fun j => ‖basis j‖) D (2*a*k₁) η ∧
      (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, lengths t) ∧
      (∀ w e j t, (u.Δ w e j t).natAbs ≤ widths j t) ∧
      (∀ t, (lengths t : ℝ) ≤ (m₂:ℝ)*(D:ℝ)^(2*a)*R₀^C₁) ∧
      (∀ j t, (widths j t:ℝ) ≤ ‖basis t‖) ∧
      0 ≤ P ∧ (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) ∧
      (∀ w e p, (u.scalar w e p).re = 0) ∧

      P ≤ (2:ℝ)^(R₀^z₁) ∧
      u.L₀ ≤ 2^(m₂^4) ∧ (2:ℝ)^(-(m₂:ℝ)^4)/3 ≤ u.ε ∧
      u.a₁ ≤ 2^(m₂^4) ∧ u.b₁ ≤ 2^(m₂^4) ∧
      (∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2:ℝ)^((m₂:ℝ)*R₀^z₁)) ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      (err:ℝ)*smoothR m₂^3 ≤ Fintype.card X) →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  have hk₁ : 0 < k₁ := by omega
  have hb : 0 < 100*b*k₁ := by positivity
  have scale := (selected_scales hb hs).1
  filter_upwards [box_projected_node_bounds system shared support comparison hk hb₀ hs hC₀ hT₀ hE₀ hE₁
      fieldC fieldE c C₁ c₁ z₁ γ hc₁ hzhigh hE₂,
    target_tolerance scale (show 0 < 1/((100*b*k₁:ℕ):ℝ) by positivity) z₁ (by linarith),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j cols bounds hr
  intro κ e h a η eqns y r pool m₂ D modulus k₃ s₁ m₁ J₂ W L₀
  obtain ⟨w,A,B₀,hw,hwb,hBA,hA,hspan,hQ,direct⟩ := cols
  refine ⟨w,A,B₀,hw,hwb,hBA,hA,hspan,hQ,?_⟩
  intro enum basis f K F _ _ _ _ _ _ _ _ _ nz haux hdv comp hc act z τ i hi fw
    d H₁ σ₁ W₂ κ₁ _ _ _ _ _ _ W₃ κ₃ _ _ _ _ hcard full idx key S₀ _ hsame coord rest β
    X _ _ _ e₁ hfield hκ hfull hrest hW₂ U₂ V₂ huv hvu Z₁ Z₂ JL JR BL BR hJL hJR hB₀
    hz₁ hz₂ hs₁ hs₂ hnorm hlevel data r₂ B₃ δ₂ hB₃ hδ₂ hbase hround
  intro b₁ tol α
  have hR : 1 ≤ smoothR m₂ := hr
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hB : 1 ≤ (2:ℝ)^W := Real.one_le_rpow (by norm_num) hW
  have hα : 0 ≤ α := by unfold α tol; positivity
  have hsum : b₁ + α ≤ (2:ℝ)^W := bounds.2.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
        (show 2*z₁+4 ≤ E₀+1 by linarith)) (Nat.cast_nonneg _)))
  exact direct (κ₃:=κ₃) enum haux hdv comp hc act z τ i hi fw hcard full idx key S₀ hsame
    coord rest β e₁ hfield hκ hfull hrest hW₂ U₂ V₂ huv hvu Z₁ Z₂ JL JR BL BR hJL hJR hB₀
    hz₁ hz₂ hs₁ hs₂ hnorm hlevel data b₁ ((2:ℝ)^W) α hB le_rfl hα bounds.2.1 hsum
    r₂ B₃ δ₂ hB₃ hδ₂ hbase hround

end Q484.Tensor

#print axioms Q484.Tensor.box_projected_node_tolerance
