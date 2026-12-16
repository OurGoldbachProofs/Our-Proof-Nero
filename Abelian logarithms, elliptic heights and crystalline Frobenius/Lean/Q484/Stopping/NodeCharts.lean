import Q484.Stopping.NodeFloor
import Q484.Upper.AssembleCosetCharts
import Q484.Upper.PhysicalWindowPoly
import Q484.Stopping.NodeCoordinates
import Q484.Stopping.NodeRank
import Q484.Stopping.NodeSize
import Q484.Stopping.NodeField

namespace Q484.Stopping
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
theorem node_charts {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₁ b : ℕ} (hk : 2 ≤ k₁) (hb₀ : 0 < b)
    {a C₀ E₀ T₀ E₁ : ℝ} (ha₀ : 0 < a) (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (fieldC : ℝ) (fieldE c : ℕ) :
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
    let W₁ := (m₂:ℝ)^E₁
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
    {w : ℕ} (f : (Fin w → ZMod modulus) →+ (κ → ZMod modulus))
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
    (bound B₁ b₁ : ℝ) (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)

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
    0 < Fintype.card X →

    (r₂:ℝ) / Fintype.card X ≤ (smoothR m₂^18)⁻¹ →
    ∀ (A₃ B₄ b₄ c₄ : ℝ), 0 ≤ b₄ → 0 ≤ c₄ →
    (∀ t i j, ‖U₂ t i j‖ ≤ b₄) → (∀ t i j, ‖V₂ t i j‖ ≤ c₄) →
    let S := (Finset.univ : Finset (Finset (Fin k₁)))
    let phase := fun t s (i : Fin k₁ → Fin modulus) => signedPhase
      (fun x => ∑ a : ↥S, (∏ j ∈ a.val, x j) • q t a) s (fun j => (i j).val)
    let order := J₂ + full.card * (m₂-1)
    let size := max 1 (A₃ * ((order : ℝ) * (1 + Fintype.card σ₁ * max 0 B₄)^order))
    let dim := Fintype.card (CouplingColumns full m₂ J₂ (Multiplicative S₀) W₂ k₁ modulus)
    (∀ t s i w l, ‖Complex.exp (phase t s i w l).1‖ ≤ A₃) →
    (∀ t s i w l j, ‖(phase t s i w l).2 j‖ ≤ B₄) →
    (dim : ℝ) * ((dim * (b₄ * size)) * c₄) ≤ B₃ →
    (∀ t (v : Fin k₁ → ℤ), (∀ j, (v j).natAbs ≤ m₂) →
      Nonempty (ShiftChart τ.toRingHom (Z₁ t v) (C t) v r₂ δ₂)) →
    (∀ t s, Nonempty (CouplingChart τ.toRingHom (Z₂ t s) full m₂ J₂ (C t) (R t) S (q t) s r₂ δ₂)) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      (S₀.map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    let V := U*((waveIndices x).card+1)
    let L := log d + log H₁ + 1 + 7*log 2 + 600*log U
    2*exp L*(V:ℝ)^1000 ≤ ((modulus^m₁:ℕ):ℝ) →

    (∀ g, g ≠ 1 → good g →
      let Sg := S₀.map (act g).toAddEquiv.toAddMonoidHom
      let T₀ := (Sg ⊓ f.range).comap Sg.subtype
      let d₀ := (Sg ⊔ f.range).index
      let c₀ := Nat.card (Sg ⧸ T₀)
      Sg.index = m₂ → FrequencyBudget Sg f.range (y^r) → y^r ≤ d₀ →
      ∃ (q₀ : Fin w → ℕ) (hq : ∀ i, NeZero (modulus * q₀ i)),
      letI := hq
      ∃ (u : CosetInputs Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ modulus full q₀) (err fee : ℕ),
      let A₀ := (↥full → AddChar (faceBox (fun i => modulus*q₀ i)) ℂ) × (↥full → Fin c₀)
      let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q₀ i))
      u.bound ≤ bound ∧ (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧ (∀ j, u.cost j ≤ fee) ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      2*exp L*(V:ℝ)^1000 ≤ Fintype.card I₀ ∧
      (∏ i, q₀ i) * full.card * 2 * V^1000 ≤ d₀ ∧
  
      (err:ℝ)*smoothR m₂^3 ≤ Fintype.card X ∧
      (fee:ℝ)*smoothR m₂^3 ≤ Fintype.card X) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    ∀ {Γ : Type}, PlanarInput Γ →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by

  have hk₁ : 0 < k₁ := by omega
  have hE : 0 ≤ E₀+1 := by linarith
  filter_upwards [node_coordinates scale hk₁ hb₀ ha₀ hC₀ hT₀ hE₀,
    node_rank scale hk, node_size scale hk₁ c, physicalWindowPoly scale hk₁ ha₀ hE hE₁,
    scale.m_top.eventually (node_field_bounds hk₁ fieldC fieldE),
    scale.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    scale.coordinate_grid hk₁ hb₀, node_floor scale hk₁] with j hc₀ hr₀ hsz win fieldBound hm₂ hR grid floor₀
  intro m₂ D modulus U x s₁ m₁ J₂ W W₁ L₀ K F _ _ _ _ _ _ _ _ _ κ _ _ e pool _ aux nz
    haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool d H₁ σ₁ W₂ κ₁ _ _ _ _ _ _
    k₃ W₃ κ₃ _ _ _ _ hcard w f pr hpr hfr full idx key S₀ _ hsame hi₀ h hS₀ coord rest β
    X _ _ _ e₁ hfield hκ hfull hrest hW₂ hH U₂ V₂ huv hvu Z₁ Z₂ JL JR BL BR hJL hJR hB₀
    hz₁ hz₂ hs₁ hs₂ hnorm hlevel data hd bound B₁ b₁ B α hB hb ha hα hb₁ r₂ B₃ δ₂ hB₃ hδ₂
    hbase hround
  intro v H₀ Ξ encode Z e₀ C R q hX budget A₃ B₄ b₄ c₄ hb₄ hc₄ hu₄ hv₄ S phase order size dim
    hphase hdir hsize left right
  intro good V L hS coords hbound hWb hB₁ hWB₁ Γ planar
  obtain ⟨hx,hx',hwave,hnk,hn,hs,hsU,hrad,hsplit⟩ := hc₀
  change 0 < m₁*s₁ at hs
  have hdim : 0 < m₁ := Nat.pos_of_ne_zero (fun he => by rw [he,zero_mul] at hs; exact lt_irrefl _ hs)
  have hs₁pos : 0 < s₁ := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hs; exact lt_irrefl _ hs)
  have hfloor := floor₀ m₁ ((Nat.le_mul_of_pos_right _ hs₁pos).trans (Nat.le_of_succ_le hn))
  have hfu : Fintype.card (↥full) ≤ U := by
    have hκ' : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨e⟩
    have hm₁ : m₁ = Fintype.card (↥full) * Fintype.card κ := by
      simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr coord
    have hstep : m₁ ≤ m₁*s₁ := Nat.le_mul_of_pos_right _ hs₁pos
    exact (Nat.le_mul_of_pos_right _ hκ').trans (hm₁.symm.le.trans (hstep.trans (Nat.le_of_succ_le hn)))
  obtain ⟨hM,hlev,hu,hm,hW,hα',hwidth,hbits,hbase',hround'⟩ :=
    hsplit _ hfu _ _ _ _ hlevel hbase hα hround
  have hd₁ := hsz full S₀ hi₀ idx e₁ hκ hfull hrest hW₂
  obtain ⟨hrank,hrd,hr₁,hbudget⟩ := hr₀ S₀ h hS₀ e₁ coord.toEmbedding hH hdim hd₁
  have hmw : (m₂:ℝ) ≤ W := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (show 1 ≤ smoothR m₂ from hR) hE)
  obtain ⟨hK,hdeg,hdisc⟩ := fieldBound K W (.inr hmw) hfield
  refine assembleCosetCharts (κ₃:=κ₃) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    win hcard f pr hpr hfr full idx key S₀ hsame hi₀ h hS₀ coord rest β e₁
    U₂ V₂ huv hvu x Z₁ Z₂ hk₁ JL JR BL BR hJL hJR hB₀ hz₁ hz₂ hs₁ hs₂ hnorm
    hM hlev le_rfl hwave hnk hrank hrd le_rfl hd₁ hn hu hm le_rfl hx hx' data hW hs hd hsU
    hK bound B₁ b₁ B α hB hb ha hα' hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad hbase' hround' hX (hbudget r₂ hX budget)
    A₃ B₄ b₄ c₄ hb₄ hc₄ hu₄ hv₄ hphase hdir hsize left right
    hS hfloor hr₁ ?_ hbound hWb hB₁ hWB₁ planar
  intro g hne hg Sg T₀' d₀ c₀ hsg hfg hdg
  obtain ⟨q₀,hq,hq'⟩ := coords g hne hg hsg hfg hdg
  letI := hq
  obtain ⟨u,err,fee,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hq'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,charge⟩ := grid
  exact ⟨q₀,hq,u,err,fee,h₁,h₂,h₃,h₄,h₅,h₆,charge _ _ _ h₇ h₈⟩

end Q484.Stopping




