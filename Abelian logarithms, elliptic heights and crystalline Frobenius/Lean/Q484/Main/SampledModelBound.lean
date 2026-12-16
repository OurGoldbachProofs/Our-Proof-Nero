import Q484.Main.SamplingDataBound
import Q484.Readout.ScaledLetterBound
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

theorem sampled_markBound {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (c : E.parameters (Fin n)) (good : chartGood c)
    (h : receivingChart Ω p E e l) (hggk : GGKComparison (K := K) A)
    (fw : ∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E u i q) :
    ∃ (m₀ : ℕ) (u₀ : A.variety.left ⟶ space (Fin m₀) K) (i : Fin m₀),
      IsClosedImmersion u₀ ∧ u₀ ≫ projection (Fin m₀) K = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ u₀ ⁻¹ᵁ U K i ∧
      ∃ (hV : IsAffineOpen (u₀ ⁻¹ᵁ U K i))
        (s : (u₀ ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
        (hs : s ≫ E.projection.left = (u₀ ⁻¹ᵁ U K i).ι)
        (q : poly K i →ₐ[K] Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
        Function.Surjective q ∧ (∀ p, q p = u₀.app (U K i) (chartEquiv K i p)) ∧
        ∃ (a b : ℕ) (t₀ : Fin a → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i))
          (w : Fin b → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
          δ ≠ 0 ∧ Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
          SectionBounds K (fun j => q (X j)) t₀ w δ ∧
          Function.Surjective (aeval (R := K) (localizedFamily δ t₀ w)) ∧
          IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ∧
          Function.Surjective (aeval (R := K) (totalCoords E hV δ s hs (localizedFamily δ t₀ w))) ∧
          ∃ f : A.variety.left ⟶ space (Veronese.Coord (Fin m₀)) K, IsClosedImmersion f ∧
            f ≫ projection (Veronese.Coord (Fin m₀)) K = A.variety.hom ∧
            f ⁻¹ᵁ U K none = A.variety.left.basicOpen δ ∧ Nonempty (f ⁻¹ᵁ U K none) ∧
      let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
      let Y := totalCoords E hV δ s hs (localizedFamily δ t₀ w)
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        uniformReceiving (Ω := Ω) E e (l P) Z Y B p P ∧
        ∃ (r : ℤ) (hx : pointSupport E.total (r • P).toMul ∈ Z),
          sampledModelBound (receivingRegular E Z Y hx) c good P := by
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,select⟩ := h
  refine ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,?_⟩
  intro W hW
  obtain ⟨P,g,hd,hg,hz,hp,small,div,recv⟩ := select W hW
  have hn : Nonempty (A.variety.left.basicOpen δ) := hopen ▸ hne
  obtain ⟨r,hx⟩ := receiving_multiple E P hd (A.variety.left.basicOpen δ) hn
  refine ⟨P,g,hd,hg,hz,hp,small,div,recv,r,hx,?_⟩
  intro period exp hexp onto ker mark scale aux hscale k hk
  have solved := scaledLetterBound E period exp hexp onto ker u i he hm q happ s hs (fw u i q)
    δ t₀ w hbounds hx haff hall c good f hf none hopen P (silvermanHeight_of_ggk hggk)
    mark hscale hk
  obtain ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := solved
  refine ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [choose] with b' hb'
  intro R α β hα hβ M₂
  obtain ⟨C₂,hC₂,run⟩ := hb' α β hα hβ
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [run] with j hj
  obtain ⟨hr,hr',hW',hN,hη,hη',levels⟩ := hj
  refine ⟨hr,hr',hW',hN,hη,hη',?_⟩
  intro hn'
  obtain ⟨bad,hbad,level⟩ := levels
  refine ⟨bad,hbad,?_⟩
  intro F Ω' _ _ _ _ _ _ _ _ _ Q labels inj sur fixed point vals eq
  unfold levelSamplingBound
  intro t g' l' i' e'
  exact level (Ω := Ω') Q labels inj sur fixed point vals i' e' eq

end Q484.Main
