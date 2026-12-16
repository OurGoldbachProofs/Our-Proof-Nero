import Q484.Main.RegisterEvent
import Q484.PositiveSection.RegisterPhysicalData
import Q484.MovingCompare.OrbitRegisterField
import Q484.MovingCompare.OrbitRegister
import Q484.MovingCompare.OrbitProbability
import Q484.MovingCompare.FullScale
import Q484.Upper.BoxSelectedStream

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing
namespace Q484.Main
open Q484.Upper Q484.MovingCompare Q484.Scales Q484.Quant Q484.Readout Q484.Geometry
open Q484.PositiveSection Q484.TangentBase Q484.Stopping Q484.Arch Q484.Smooth
open Q484.Spread Finset
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ} [Nonempty (Fin n)]

/-- The same marked tower controls every choice of the complementary graphs. -/
theorem register_probability (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    {k p b : ℕ} {j q : ℕ → ℕ}
    (hk : 2 ≤ k)
    (hb : 100*(Fintype.card (Fin 1 × Letter (Fin n)))^k*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period (baseCoordinates ℂ params good) (2 * Real.pi * Complex.I))
      (baseCoordinates ℂ params good mark) p b
      ((Fintype.card (Fin 1 × Letter (Fin n)))^k) r (j r) (q r))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (L : ℕ → IntermediateField K Ω)
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r))
    (Z : ℝ) (z : ℕ) :
    let t := baseCoordinates ℂ params good
    let d := (Fintype.card (Fin 1 × Letter (Fin n)))^k
    let τ := 2 * Real.pi * Complex.I
    let F := fun r => stageSystem k τ (scaledPeriod period t τ) (t mark) d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Fin n → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤ Z*(m r:ℝ)^z) →
      registerPhysicalData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R₀ params good period mark (fun r => degree b r (j r)) (1/(b:ℝ)) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ u, label r u = y)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (v : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g v)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-(1/(b:ℝ))) := by
  intro t d τ F P m N W label B hB disc data
  have hdim : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := Fintype.card_pos
  have hk' : 0 < k := by omega
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have scales := (selected_scales hb' hs).1
  let g := Module.finrank K (lieSpace A.variety A.origin)
  obtain ⟨D₁,hD,cc,d₀,hd,run⟩ := data
  obtain ⟨b₀,levelData⟩ := run.exists
  let C := ((d₀+6:ℕ):ℝ)+1+0+(k:ℝ)+70+((b₀:ℝ)+1)+1+20
  have boxes := levelData 0 le_rfl C le_rfl
  let x := 2*((k:ℝ)+65)+((d₀+10:ℕ):ℝ)
  let exponent := ⌈3*(10*x)+4⌉₊ + (d₀+2+(62*(g+1)+4))
  have hx : 2*((k:ℝ)+65) ≤ x := le_add_of_nonneg_right (by positivity)
  have hx' : ((d₀+10:ℕ):ℝ) ≤ 10*x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 3*(10*x)+4 ≤ ((exponent+135:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have he' : d₀+2+(62*(g+1)+4) ≤ exponent := Nat.le_add_left _ _
  have stream := boxSelectedStream period t mark hb hs hk C x d₀ cc g exponent
    (by omega) hx hx' he he'
  apply orbit_galois_probability E hs (by positivity : 0 < 1/(b:ℝ))
    (by positivity : 0 < ((exponent+135:ℕ):ℝ)) hb' hk' (z+1) planes (fun r => ↥(L r)) Q label B hB
  filter_upwards [hs,boxes,stream,disc,scales.m_top.eventually (orbit_register_field Z z),
    full_scale scales 1] with r sel box localStream hdisc hfield hfull
  intro nz haux hdv hi ho hf v
  letI : NumberField (L r) := towerNumberField K (L r)
  letI : IsGalois K (L r) := towerGalois K (L r)
  have hβ : 0 < ⌈X (m r)^3⌉₊ := by simpa only [pow_one] using hfull.1
  letI : Nonempty (Fin ⌈X (m r)^3⌉₊) := ⟨⟨0,hβ⟩⟩
  refine ⟨fw (L r),fun _ => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,sampleData⟩ := register_event sel
  obtain ⟨hS,_,samp,_⟩ := sampleData haux hdv (B r) (hB r) v
  obtain ⟨hdeg,hdisc'⟩ := hfield (L r) hdisc
  obtain ⟨_,_,_,_,_,_,ζ,_,_,letters⟩ := box.2
  let φ := (conjugateEmbedding K (L r) Ω 1).restrictScalars ℚ
  have him' : φ (algebraMap K (L r) im) = Complex.I :=
    (orbit_register_embedding K (L r) Ω im him).1
  let S := samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin n))) (P r)
    haux hdv (fun l => pulledGraph (hB r l) (v l))
  refine localStream (K := ↥(L r)) (K₀ := K) (E := fieldRows E.total (L r)) (label r) hi ho (Q r) hf S φ ζ im (z+1) hS samp him' hdeg hdisc' ?_
  intro idx coord
  rw [Matrix.inv_eq_left_inv hD]
  have hm₁ : 0 < (Fintype.card (Fin 1 × Letter (Fin n)))^k*⌈X (m r)^3⌉₊^k :=
    Nat.mul_pos (pow_pos hdim _) (pow_pos hβ _)
  have raw := letters idx coord (Q484.Compression.gridActive (s := gridS k (m r))) S hm₁
  exact raw

end Q484.Main
