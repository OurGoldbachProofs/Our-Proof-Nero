import Q484.Mixed.BadFraction
import Q484.Mixed.MarkedGrid

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Main

set_option maxHeartbeats 1800000

theorem mixed_good_rows {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ {d N : ℕ} [NeZero N] (_ : d = 2*g) (_ : ¬ p ∣ N)
      {T : Type} [Fintype T] (D : IntermediateField K Ω) (σ : D →ₐ[K] L)
      (label : (Fin d ⊕ T → ZMod N) →+ vectorPoints E T D)
      (expE : (Fin d → ℂ) →+ fieldRows E.total ℂ),
      (∀ z, expE z = 0 ↔ ∀ a, ∃ n : ℤ, z a = n) →
      (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w) →
      ∀ (Q : vectorPoints E T D) (z : vectorPoints E T L)
      (v : Fin d → L) (expA : (Fin d → L) → E.ambientPoints L)
      (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ),
      expA 0 = 0 →
      (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (Y + expA (t • v))) →
      ∀ (j : ℕ) (b : Fin d ⊕ T → ZMod N),
      (j • z).1 = expA (((j : L) / (N : L)) • v) →
      (∀ x, receivingVector E T σ (j • Q + label x) =
        j • z + receivingVector E T σ (label (x + j • b))) →
      ∃ B : Finset (Fin d ⊕ T → ZMod N),
        B.card * N^2 ≤ 2*C * Nat.card (Fin d ⊕ T → ZMod N) ∧
        ∀ x ∉ B, rowBound E V X H (receivingVector E T σ (label x)).1 ∧
          rowBound E V X H (receivingVector E T σ (label (x + j • b))).1 ∧
          rowBound E V X H (receivingVector E T σ (j • Q + label x)).1 := by
  obtain ⟨C,hC⟩ := bad_fraction E f fw i hn g hg hdim
  refine ⟨C,?_⟩
  intro d N inst hd hp T _ D σ label expE ker hl Q z v expA V J X H h0 bound j b hz shift
  let k := (towerPoints K Ω ℂ E.total).comp (towerPoints K D Ω E.total)
  have ki : Function.Injective k :=
    (complexTower_injective Ω E).comp (towerPoints_injective K D Ω E.total)
  have hlabel (w : Fin d ⊕ T → ZMod N) :
      k (label w).1 = periodValue expE N (fun a => w (.inl a)) := congrArg Prod.fst (hl w)
  obtain ⟨B,hB,good⟩ := hC hd σ label expE ker k ki hlabel (j • b)
  exact ⟨B,hB,fun x hx => mixed_row_bounds E f hp i σ label Q z v expA V X H h0 bound
    j x (j • b) hz (shift x) (good x hx)⟩

end Q484.Mixed
