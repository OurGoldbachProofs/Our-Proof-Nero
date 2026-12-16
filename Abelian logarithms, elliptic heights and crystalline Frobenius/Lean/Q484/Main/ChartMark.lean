import Q484.Main.ReceivingChart
import Q484.Geometry.ReceivingRegular

open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Choose a rational point of definition for the chart after the mark.
The finite generating family and the receiving bound remain fixed. -/
theorem chart_mark {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (h : receivingChart Ω p E e l) :
    ∃ (I : Type) (_ : Fintype I) (f : A.variety.left ⟶ space I K) (i : I),
      IsClosedImmersion f ∧ f ≫ projection I K = A.variety.hom ∧
      ∃ (J : Type) (_ : Fintype J) (Z : E.total.left.Opens) (Y : J → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = Z ∧ IsAffineOpen Z ∧
      Function.Surjective (aeval (R := K) Y) ∧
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
        ∃ (r : ℤ) (C : RegularChart E.total (r • P).toMul J),
          C.U = Z ∧ HEq C.coord Y ∧
          (letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ q : MvPolynomial J K, aeval C.coord q = s) ∧
          uniformReceiving (Ω := Ω) E e (l P) C.U C.coord B p P := by
  obtain ⟨m,u,i,_,_,_,hV,s,hs,q,_,_,a,b,t₀,w,δ,_,_,_,_,haff,hall,f,closed,hf,hopen,hne,
    B,hB,select⟩ := h
  let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
  let Y := totalCoords E hV δ s hs (localizedFamily δ t₀ w)
  refine ⟨_,inferInstance,f,none,closed,hf,_,inferInstance,Z,Y,?_,haff,hall,B,hB,?_⟩
  · rw [hopen]
    <;> rfl
  intro W hW
  obtain ⟨P,g,hd,hg,zero,hp,small,div,recv⟩ := select W hW
  have hn : Nonempty (A.variety.left.basicOpen δ) := by
    rw [← hopen]
    exact hne
  obtain ⟨r,hx⟩ := receiving_multiple E P hd (A.variety.left.basicOpen δ) hn
  exact ⟨P,g,hd,hg,zero,hp,small,div,recv,r,receivingRegular E Z Y hx,rfl,HEq.rfl,
    receivingRegular_gen E Z Y hx hall,recv⟩

end Q484.Main

