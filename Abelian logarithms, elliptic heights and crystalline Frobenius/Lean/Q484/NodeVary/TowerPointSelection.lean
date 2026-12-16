import Q484.NodeVary.PointSelection
import Q484.Division.ReceivingSplit
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.NodeVary
open Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Scales

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange

theorem towerPointSelection {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E e v C.U C.coord B k m D Q label)
    (P : E.points) (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    [IsClosedImmersion f] (hf : f ≫ projection Idx K = A.variety.hom)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hne : Nonempty (f ⁻¹ᵁ U K i))
    (hC : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hk : 0 < k) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) 
    {degrees : ℕ → ℕ} (scale : PaperScale m degrees)
    (hsil : SilvermanHeight (K := K) A) {z : ℝ} (hz : 65 ≤ z)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(Fintype.card (Fin n)^2+Fintype.card (Fin n)+1))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (D r), m r ^ k • t = 0 → ∃ y, label r y = t) :
    ∃ c e₀ height : ℕ, Fintype.card (Option (Fin n)) * g ≤ c ∧
    ∃ (Cinc : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧ ∀ᶠ r in atTop,
      let N := m r ^ k
      let s := ⌈smoothR (m r)^31⌉₊^2
      ∀ [NeZero N] [NumberField (D r)],
      0 ≤ smoothR (m r)^z ∧
      (∀ x (hx : chartKeep C 0 (label r) x), jointEnvelope (K := D r)
        (fun v => ∃ j u, sectionValue C.U (C.coord u)
          (gridBlock 0 (label r) x j).toMul.left (hx j) = v) (smoothR (m r)^z)) ∧
      gridSelection (E := E) C (Q r) (label r) place p g s c e₀ height Cinc H G := by
  obtain ⟨c,e₀,height,hcg,Cinc,H,G,hH,hG,sel⟩ :=
    pointSelection E e v C B p hn place heq rows P params hc bost f i hf hi hne hC count hggk
      hpos hk g hg hdim scale hsil hz (by simpa only [Fintype.card_fin] using size)
  refine ⟨c,e₀,height,hcg,Cinc,H,G,hH,hG,?_⟩
  filter_upwards [sel,data] with r Hsel hdata
  intro N s inst nf
  obtain ⟨hpoint,hrows,hselect⟩ := @Hsel inst nf
  refine ⟨hpoint,hrows,hselect ?_ hdata.2.1⟩
  apply towerPoints_injective K (D r) Ω E.total
  rw [map_nsmul, hdata.1]
  exact (restrict_base E (towerArrow K (D r) Ω) P).symm

end Q484.NodeVary
#print axioms Q484.NodeVary.towerPointSelection
