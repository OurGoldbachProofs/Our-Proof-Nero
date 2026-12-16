import Q484.Main.ChartLetters
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open Q484.AddChange

/-- The approximation and height estimates use the very same generators
on the discriminant open. The bound B is fixed before the small multiple. -/
theorem named_chart {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (c : E.parameters (Fin n)) (good : chartGood c)
    (h : receivingChart Ω p E e l) (hggk : GGKComparison (K := K) A) :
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
          characterControl (receivingRegular E Z Y hx) c good P := by
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,select⟩ := h
  refine ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,?_⟩
  intro W hW
  obtain ⟨P,g,hd,hg,hz,hp,small,div,recv⟩ := select W hW
  have hn : Nonempty (A.variety.left.basicOpen δ) := hopen ▸ hne
  obtain ⟨r,hx⟩ := receiving_multiple E P hd (A.variety.left.basicOpen δ) hn
  refine ⟨P,g,hd,hg,hz,hp,small,div,recv,r,hx,?_⟩
  let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
  let Y := totalCoords E hV δ s hs (localizedFamily δ t₀ w)
  exact projectiveCharacter (receivingRegular E Z Y hx) haff c good
    (receivingRegular_gen E Z Y hx hall) f hf none
    (congrArg (fun T => E.projection.left ⁻¹ᵁ T) hopen) P (silvermanHeight_of_ggk hggk)

end Q484.Main
