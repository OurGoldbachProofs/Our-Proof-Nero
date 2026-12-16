import Q484.JointCrystal.CurveBoxProduct
import Q484.JointCrystal.CurveBoxEvent
import Q484.Upper.BoxResolvedOrbit
namespace Q484.JointCrystal
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem curveBoxOrbit {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {e : Fin k → Col I (PairIndex I)}
    {initial : Set ((Fin k → Col I (PairIndex I)) → ℤ)}
    {p b c : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b c r (j r) (q r) (pool r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*c*k) (ha'₀ : a = 1/(b:ℝ)) (C z c₁ : ℝ) (d₀ : ℕ)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower k (rawFrame u v₀ mark)) initial c (level b c) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      ∃ (w : ℕ) (A : Matrix (Fin k → Col I (PairIndex I)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Col I (PairIndex I)) ℤ),
      0 < w ∧ w ≤ c ∧ B * A = 1 ∧ (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      (Q484.Criterion.ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ (enum : Fin c ≃ (Fin k → Col I (PairIndex I))),
      ∀ [NeZero N] {K K₀ : Type} [Field K₀] [NumberField K₀]
        [Field K] [NumberField K] [Algebra K₀ K] [IsScalarTower ℚ K₀ K] {k₃ m₁ s : ℕ}
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := (Fin (m₁*s) × Bool) × ((Fin k → ℤ) ⊕ Finset (Fin k))
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))
      S₀.index = m ∧ ¬ p ∣ m ∧
      (∀ [Fintype S₀], sampledBounds (tensorPower k (rawFrame u v₀ mark)) m k N S₀) ∧
      ∀ (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin k → Col I (PairIndex I)) N)
        (e₀ : ℤ), Nonempty (ActualColumnImage I k e₀ P hd σ) →
      ∀ (g : K ≃ₐ[K₀] K), let t := Scales.count b r (j r); let y := window b r (j r); 0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f →
      let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
      g ≠ 1 ∧ Sg.index = m ∧ y^t ≤ (Sg ⊔ (Q484.Criterion.ColumnMap N A).range).index ∧
      let d₁ := (Sg ⊔ (Q484.Criterion.ColumnMap N A).range).index
      let D₁ := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (Q484.Criterion.ColumnMap N A).range).comap Sg.subtype)))
      let κ := ↥(allSelections (Fin k) (β × Fin d))
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
      let v := fun t y => A (enum y) t
      let q₀ := sideMultiplier (fun j => ‖v j‖) D (2*a*k) (1/2)
      let prec := precision a m D
      let aux := auxU k m
      ∀ (t₀ : Fin (m₁*s) × Bool) (τ : K →ₐ[ℚ] ℂ) (x : ℝ) (Z : Ξ → Matrix X₀ X₀ K)
        (digits : Fin (m₁*s) × Bool → ℤ → List Ξ)
        (ha' : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter m l ∧ (t,l) = a)
        {exponent : ℝ} (hM : 4 ≤ m) (hf : full.card ≤ m)
        (hx : 0 < Fintype.card X₀) (hX : Fintype.card X₀ ≤ 2^(m^4))
        (he₀ : 3*(10*z)+4 ≤ exponent)
        (hp : 16*((m:ℝ)*R^exponent) ≤ prec)
        (model : BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax)
    (corr : Matrix X₀ X₀ K) {cap power : ℕ} {B₁ : ℝ} (hpower : 3 ≤ power)
    (hR : 4 ≤ R) (hpos : 0 ≤ B₁)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X₀*B₁)
    {H₀ : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {a₁ stage rank : ℕ}
    (hlen : ∀ t z, (digits t z).length ≤ k*(3*2^k)),

    (Fintype.card κ : ℝ) ≤ R^c₁ →
    2 ≤ aux → full.card ≤ aux → 1 + w ≤ aux^500 →


    (Fintype.card D₁ : ℝ) ≤ (2 : ℝ) ^ (R ^ (10*z)) →
    (Fintype.card W₀ : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R ^ (10*z)) →
    (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ (10*z)) →
    (∀ U : Fin k → ℕ, (∀ t, (U t : ℝ) ≤ (m : ℝ) * (D : ℝ)^(2*a) * R^C) →
      ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ (10*z))) →
    (N : ℝ) ≤ (2 : ℝ) ^ (R ^ (10*z)) →
    (full.card : ℝ) ≤ (m : ℝ) * R ^ (10*z) →
    ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ (10*z)) →
    (k₃ : ℝ) ≤ R ^ (10*z) →
    (J : ℝ) ≤ (m : ℝ) * R ^ (10*z) →
    let budget := (m:ℝ)*R^exponent
    let height := prec + 3*(m:ℝ)^10
    let pad := (Nat.card D₁*N^w*(∏ i,q₀ i))^full.card * tileRows d₁ (∏ i,q₀ i)^full.card * H₀ - Fintype.card X₀
    (∀ {Ω : Type} (word : List Ω) (model size : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ)*R^3 ≤ Fintype.card X₀*(1+B₁)) →
      (∀ a ∈ word, (size a:ℝ)*R^3 ≤ Fintype.card X₀*(1+B₁)) →
      (word.length:ℝ) ≤ ((k*(3*2^k):ℕ):ℝ)*R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0)+(word.map size).sum) ≤ cap) →
    LetterVolume (m₁*s) a₁ stage ((Nat.card D₁*N^w*(∏ i,q₀ i))^full.card)
      (tileRows d₁ (∏ i,q₀ i)^full.card) H₀ (rank + (waveIndices x).card * (cap+cap)) →
    ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X₀ else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m₁*s) a₁ stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by

  have scale := curveBoxScales hb hs
  have hz₀ : 0 ≤ 10*z := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc' : 0 < c := by
    by_contra! hc
    have hc₀ : c = 0 := by omega
    simp [hc₀] at hchoose
    omega
  filter_upwards [curveBoxEvent h u v₀ hu hv mark cross hb hs hk ha C z d₀ hz hz',
    boxResolvedOrbit scale k c C c₁ (10*z) hz₀,
    curveBoxProduct (κ := Fin k → Col I (PairIndex I)) hc' (by omega : 0 < k) hchoose
      (hs.mono fun _ h => h.stage)] with r event orbit hproduct
  intro F P m D N R β J J₀ side Wmax tol M direction
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,res⟩ := event
  refine ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,?_⟩
  intro enum hn K K₀ _ _ _ _ _ _ k₃ m₁ s P₀ _ _ G full X₀ Ξ primes haux hd W hc f S₀
  obtain ⟨hi,hnp,hbnd,run⟩ := res enum (T := Fin (m₁*s) × Bool) (K := K) (k₃ := k₃) P₀ haux hd W hc f
  refine ⟨hi,hnp,hbnd,?_⟩
  intro σ e₀ hσ g t y ht hy hl he Sg
  obtain ⟨hne,hindex,hsize,finish⟩ := run σ e₀ hσ g t y ht hy hl he
  refine ⟨hne,hindex,hsize,?_⟩
  intro d₁ D₁ κ P₁ W₀ v q₀ prec aux t₀ τ x Z digits ha' exponent hM hf hx hX he₀ hp model
  intro corr cap power B₁ hpower hR hpos hcorr H₀ idx a₁ stage rank hlen hk' haux' hfu hdim
  obtain ⟨hnz,hprod⟩ := hproduct A B hw' hBA hA enum
  have hbound := hprod d₁ hsize
  rw [← ha'₀] at hbound
  have hxpos : 0 < X m := by
    rw [X,Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) (Real.log_pos (by norm_num))
  letI : Nonempty β := ⟨⟨0,Nat.ceil_pos.mpr (pow_pos hxpos 3)⟩⟩
  have res' := finish t₀ Z (orbitEmbedding τ g).toRingHom model
  exact orbit w hw hw' (m := m₁) (s := s) (G := G) (k := k₃) (J := J) (J₀ := J₀)
    Sg A enum P₀ a (lt_of_lt_of_le (pow_pos hy t) hsize) τ g x Z digits ha'
    (exponent := exponent) (precision := prec) hM hf hx hX he₀ hp res' corr
    (cap := cap) hpower hR hpos hcorr idx (a := a₁) (stage := stage) (rank := rank)
    hlen rfl hk' haux' hfu hdim hnz (by positivity) hbound
end Q484.JointCrystal


