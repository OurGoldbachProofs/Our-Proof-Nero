import Q484.Stopping.BoxNodeDirect
import Q484.Upper.BoxScaleVary
namespace Q484.Upper

open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression

open Filter
theorem boxNodeCoset {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₁ b : ℕ} (hk : 2 ≤ k₁) (hb₀ : 0 < b)
    {a C₀ E₀ T₀ E₁ : ℝ} (ha₀ : 0 < a) (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 10 ≤ E₁)
    (fieldC : ℝ) (fieldE c : ℕ)
    (C₁ c₁ z₁ η : ℝ) (hz₁' : 0 ≤ z₁) (hE₂ : 3*z₁ ≤ E₀)
    (hη : 0 < η) :
    ∀ᶠ j in atTop,
    let m₂ := seq j
    let D := deg j
    let modulus := m₂^k₁
    let U := auxU k₁ m₂
    let x := gridY m₂
    let s₁ := gridS k₁ m₂
    let m₁ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k₁
    let J₂ := jetOrder m₂
    let W := (m₂:ℝ)*smoothR m₂^(E₀+1)
    let L₀ := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k₁
    ∀ {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (fw : Q484.Local.complexBallApproximation K)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)

    {d H₁ : ℕ} {σ₁ W₂ κ₁ : Type}
    [Fintype σ₁] [DecidableEq σ₁]
    [Fintype W₂] [DecidableEq W₂] [Fintype κ₁] [DecidableEq κ₁]
    {k₃ : ℕ} {W₃ κ₃ : Type} [Fintype W₃] [DecidableEq W₃] [Fintype κ₃] [DecidableEq κ₃]
    (hcard : Fintype.card W₃ * modulus ^ k₃ = Fintype.card W₂ * modulus ^ k₁)
    {w : ℕ} (hw : 0 < w) (hwb : w ≤ b) (f : (Fin w → ZMod modulus) →+ (κ → ZMod modulus))
    (pr : (κ → ZMod modulus) →+ (Fin w → ZMod modulus))
    (hpr : Function.LeftInverse pr f)
    (hfr : f.range = (integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus))
    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin modulus) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))
    (S₀ : AddSubgroup (κ → ZMod modulus)) [Fintype S₀]
    (hsame : S₀ = samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l)))
    (hi₀ : S₀.index = m₂) (h : κ → ℂ) (hS₀ : sampledBounds h m₂ k₁ modulus S₀)
    (coord : Fin m₁ ≃ ↥full × κ)
    (rest : Fin (m₁*s₁) × Bool → W₂ → (Fin k₁ → κ₁) → (↥full → (Multiplicative S₀)) → ℂ × (σ₁ → ℂ))
    (β : Fin (m₁*s₁) × Bool → W₂ → Fin k₁ → κ₁ → ℂ)
    {X : Type} [Fintype X] [DecidableEq X]

    [Nonempty (sliceData H₁ m₁ modulus s₁)]
    (e₁ : X ≃ Fin H₁ × (↥full → Fin m₂ × (Multiplicative S₀)))

    (hfield : (Module.finrank ℚ K : ℝ) + Q484.Division.rootDiscr K ≤ fieldC * (m₂:ℝ)^fieldE)
    (hκ : k₁ * Fintype.card κ ≤ c) (hfull : full.card ≤ L₀)
    (hrest : (fullᶜ).card ≤ L₀) (hW₂ : Fintype.card W₂ ≤ m₂^(c*L₀))
    (hH : 0 < H₁)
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
    (data : Fin d ≃ sliceData H₁ m₁ modulus s₁) (hd : 0 < d)
    (b₁ : ℝ) (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)

    (hα : α ≤ (2:ℝ)^(-2*precision a m₂ D)) (hb₁ : b₁ + α ≤ B)
    (r₂ : ℕ) (B₃ δ₂ : ℝ) (hB₃ : 1 ≤ B₃) (hδ₂ : 0 ≤ δ₂)
    (hbase : B₃ ≤ (2:ℝ)^((m₂:ℝ)*smoothR m₂^C₀))
    (hround : δ₂ ≤ (2:ℝ)^(-(m₂:ℝ)*smoothR m₂^T₀)),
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
    0 < Fintype.card X →

    (r₂:ℝ) / Fintype.card X ≤ (smoothR m₂^18)⁻¹ →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P₀ t l i j‖ ≤ B₃) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix X X ℂ,
      (Z (encode t l)).map τ = P₀ t l + L + E ∧ L.rank ≤ r₂ ∧ ∀ i j, ‖E i j‖ ≤ δ₂) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      (S₀.map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    let V := U*((waveIndices x).card+1)
    let L := log d + log H₁ + 1 + 7*log 2 + 600*log U
    2*exp L*(V:ℝ)^1000 ≤ ((modulus^m₁:ℕ):ℝ) →
    exp L ≤ (D:ℝ)^((η/4)*(full.card:ℝ)) →
    full.card ≤ U → Fintype.card X ≤ 2^(m₂^4) →
    let R₀ := smoothR m₂
    (Fintype.card W₃ : ℝ) ≤ (2:ℝ)^((m₂:ℝ)*R₀^z₁) →
    (Fintype.card κ₃ : ℝ) ≤ R₀^c₁ →
    (Fintype.card κ₃ : ℝ) ≤ (2:ℝ)^(R₀^z₁) →
    (modulus:ℝ) ≤ (2:ℝ)^(R₀^z₁) →
    ((fullᶜ).card:ℝ) ≤ (2:ℝ)^(R₀^z₁) →
    (k₃:ℝ) ≤ R₀^z₁ → (J₂:ℝ) ≤ (m₂:ℝ)*R₀^z₁ →
    ∀ (basis : Fin w → Fin b → ℤ), (∀ t, basis t ≠ 0) →
    (D:ℝ)^(η+2*a*k₁*(w:ℝ)) * (∏ t, ‖basis t‖) ≤ ((y^r:ℕ):ℝ) →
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
      (c₀:ℝ) ≤ (2:ℝ)^(R₀^z₁) ∧
      ((∏ t, lengths t : ℕ):ℝ) ≤ (2:ℝ)^(R₀^z₁) ∧ P ≤ (2:ℝ)^(R₀^z₁) ∧
      u.L₀ ≤ 2^(m₂^4) ∧ (2:ℝ)^(-(m₂:ℝ)^4)/3 ≤ u.ε ∧
      u.a₁ ≤ 2^(m₂^4) ∧ u.b₁ ≤ 2^(m₂^4) ∧
      (∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2:ℝ)^((m₂:ℝ)*R₀^z₁)) ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      (err:ℝ)*smoothR m₂^3 ≤ Fintype.card X) →
    ∀ {Γ : Type}, PlanarInput Γ →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by

  have hk₁ : 0 < k₁ := by omega
  have hE : 0 ≤ E₀+1 := by linarith
  filter_upwards [box_node_direct scale hk hb₀ ha₀ hC₀ hT₀ hE₀ (show 2 ≤ E₁ by linarith) fieldC fieldE c,
    boxScaleVary scale k₁ b hη C₁ c₁ z₁ hz₁' hE₁, scale.physical_limit hk₁,
    scale.m_top.eventually (eventually_ge_atTop 4),
    ((U_top hk₁).comp scale.m_top).eventually (eventually_ge_atTop (1+b)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j direct sc size hm₀ hu₀ hR₀
  intro m₂ D modulus U x s₁ m₁ J₂ W L₀ K F _ _ _ _ _ _ _ _ _ κ _ _ e pool _ aux nz
    haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool d H₁ σ₁ W₂ κ₁ _ _ _ _ _ _
    k₃ W₃ κ₃ _ _ _ _ hcard w hw hwb f pr hpr hfr full idx key S₀ _ hsame hi₀ h hS₀ coord rest β
    X _ _ _ e₁ hfield hκ hfull hrest hW₂ hH U₂ V₂ huv hvu Z₁ Z₂ JL JR BL BR hJL hJR hB₀
    hz₁ hz₂ hs₁ hs₂ hnorm hlevel data hd b₁ B α hB hb ha hα hb₁ r₂ B₃ δ₂ hB₃ hδ₂
    hbase hround
  intro v H₀ Ξ encode Z e₀ C R q P₀ hX budget hP hZ
  intro good V L hS hL hfu hd₁ R₀ hw₃ hκ₃ hκ₃' hmod hrest' hk₃ hj basis hnz hprod coords Γ planar
  have hR : 1 ≤ R₀ := hR₀
  have hU : 1024 ≤ U := size.1
  have hum : U ≤ m₂ := (Nat.le_self_pow (by decide : 500 ≠ 0) U).trans size.2.1
  have hpow : (m₂:ℝ)*R₀^(3*z₁+1) ≤ W :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)
  refine direct (κ₃:=κ₃) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool hcard
    f pr hpr hfr full idx key S₀ hsame hi₀ h hS₀ coord rest β e₁ hfield hκ hfull hrest hW₂ hH
    U₂ V₂ huv hvu Z₁ Z₂ JL JR BL BR hJL hJR hB₀ hz₁ hz₂ hs₁ hs₂ hnorm hlevel data hd
    ((2:ℝ)^((m₂:ℝ)^E₁)) ((2:ℝ)^((m₂:ℝ)*R₀^(3*z₁+1))) b₁ B α hB hb ha hα hb₁ r₂ B₃ δ₂ hB₃ hδ₂
    hbase hround hX budget hP hZ hS ?_ (by positivity) le_rfl (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow) planar
  intro g hg hgood Sg T₀' d₀ c₀ hi' hb' hd'
  obtain ⟨q₀,hq,hrest₁⟩ := coords g hg hgood hi' hb' hd'
  letI := hq
  obtain ⟨u,err,lengths,widths,P,hq₀,hx,hΔ,hℓ,hv,hP₀,hproper,hscalar,hc₀,hB₀',hP',hl,hε,
    ha₁,hb₁',hleft,split,herr⟩ := hrest₁
  have hc₀' : (Fintype.card (Fin c₀):ℝ) ≤ (2:ℝ)^(R₀^z₁) := by
    rw [Fintype.card_fin]
    exact hc₀
  have hfull' : (full.card:ℝ) ≤ (m₂:ℝ)*R₀^z₁ :=
    (Nat.cast_le.mpr (hfu.trans hum)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR hz₁'))
  have hwU : 1 + w ≤ U^500 :=
    ((Nat.add_le_add_left hwb 1).trans hu₀).trans (Nat.le_self_pow (by decide : 500 ≠ 0) U)
  obtain ⟨fee,hbnd,hM,hcost,hcap,htile,hfee⟩ :=
    sc w hw hwb σ₁ Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ modulus full q₀ u lengths widths (2*a)
      basis hx hΔ rfl hq₀ hℓ hκ₃ hv (by omega) hfu hwU hnz (by positivity)
      (hprod.trans (Nat.cast_le.mpr hd')) P hP₀ hproper hscalar hc₀' hw₃ hκ₃' hB₀' hmod hP'
      hfull' hrest' hk₃ hj hleft (hfu.trans hum) (by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) m₂)
      hX hd₁ hl hε ha₁ hb₁' L hL
  exact ⟨q₀,hq,u,err,fee,hbnd,hM,hcost,split,hcap,htile,herr,hfee⟩

end Q484.Upper

