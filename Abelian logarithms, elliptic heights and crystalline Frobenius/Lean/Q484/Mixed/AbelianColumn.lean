import Q484.Mixed.MarkedGrid
import Q484.Mixed.ProjectionCard

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Readout

set_option maxHeartbeats 1200000

theorem abelian_column {K Ω I T : Type} [Field K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    {N : ℕ} [NeZero N] (D : IntermediateField K Ω)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T D)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w)
    (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (Q : vectorPoints E T D) (hf : ∀ g : D ≃ₐ[K] D, vectorAct E T g (N • Q) = N • Q) :
    ∃ name : (I → ZMod N) →+ fieldRows E.total D,
      Function.Injective name ∧
      (∀ y, N • y = 0 → ∃ w, name w = y) ∧
      (∀ g : D ≃ₐ[K] D, g • (N • Q.1) = N • Q.1) ∧
      (∀ w, name (fun i => w (.inl i)) = (label w).1) ∧
      (∀ (j : ℕ) w, (j • Q + label w).1 = j • Q.1 + name (fun i => w (.inl i))) ∧
      ∀ w, towerPoints K Ω ℂ E.total (towerPoints K D Ω E.total (name w)) =
        periodValue expE N w := by
  let liftA : (I → ZMod N) →+ (I ⊕ T → ZMod N) := {
    toFun := fun a => Sum.elim a 0
    map_zero' := by funext j; cases j <;> rfl
    map_add' := by intro a b; funext j; cases j <;> simp }
  let name : (I → ZMod N) →+ fieldRows E.total D :=
    (AddMonoidHom.fst _ _).comp (label.comp liftA)
  let k := (towerPoints K Ω ℂ E.total).comp (towerPoints K D Ω E.total)
  have ki : Function.Injective k :=
    (complexTower_injective Ω E).comp (towerPoints_injective K D Ω E.total)
  have hv (w : I ⊕ T → ZMod N) :
      k (label w).1 = periodValue expE N (fun a => w (.inl a)) := congrArg Prod.fst (hl w)
  have same (w : I ⊕ T → ZMod N) : name (fun i => w (.inl i)) = (label w).1 :=
    ki ((hv (liftA (fun i => w (.inl i)))).trans (hv w).symm)
  refine ⟨name,?_,?_,fun g => congrArg Prod.fst (hf g),same,?_,fun w => hv (liftA w)⟩
  · intro a b h
    exact (same_projection E label expE ker k ki hv (liftA a) (liftA b)).mp
      (congrArg (E.project _) h)
  · intro y hy
    obtain ⟨w,hw⟩ := ho (y,0) (Prod.ext hy (smul_zero N))
    exact ⟨fun i => w (.inl i),(same w).trans (congrArg Prod.fst hw)⟩
  · intro j w
    rw [same]
    rfl

end Q484.Mixed
