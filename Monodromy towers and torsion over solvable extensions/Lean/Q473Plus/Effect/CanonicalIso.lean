import Q473Plus.Effect.CanonicalFrames

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory Module
universe u
variable {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem canonical_isomorphism (f : X ⟶ Y) (q : Y ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    [CharZero (Y.residueField (f (genericPoint X)))]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (n : ℕ)
    (frames : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let A := {x : Spec (.of K) ⟶ X // (x ≫ f) ≫ q = s}
      let B := {y : Spec (.of K) ⟶ Y // y ≫ q = s}
      ∃ (P : Type u) (V : B → Type u) (_ : ∀ y, AddCommGroup (V y))
        (_ : ∀ y, Module K (V y)) (_ : ∀ y, FiniteDimensional K (V y))
        (embed : ∀ y, (V y ≃ₗ[K] (Fin n → K)) → P)
        (move : ((Fin n → K) ≃ₗ[K] (Fin n → K)) → P → P)
        (family : A → P),
        (∀ y, finrank K (V y) = n) ∧
        (∀ y e g, move g (embed y e) = embed y (e.trans g)) ∧
        (∀ y z e g, embed y e = embed z g → y = z) ∧
        (∀ a : A, ∃ e, embed ⟨a.val ≫ f,a.property⟩ e = family a) ∧
        ∀ y e, ∃! a, ∃ g, move g (family a) = embed y e) : IsIso f := by
  apply classifying_isomorphism f normal
  intro K _ _
  apply bijective_on_fibers (fun x => (x ≫ f) ≫ q) (fun y => y ≫ q) _ (fun _ => rfl)
  intro s
  obtain ⟨P,V,add,modK,fin,embed,move,family,dim,equiv,forget,cls,uniq⟩ := frames K s
  have model := canonical_frames dim embed move equiv forget
  refine unique_presentation model family ?_ ?_ _ ?_
  · intro a
    obtain ⟨e,he⟩ := cls a
    exact ⟨_,e,he⟩
  · rintro _ ⟨y,e,rfl⟩
    exact uniq y e
  · intro a
    obtain ⟨e,he⟩ := cls a
    exact ⟨_,e,he,rfl⟩

end Q473Plus.Effect.Atlas
