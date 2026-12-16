import Q473Plus.Effect.ClassifyingIso
import Q473Plus.Effect.Framed

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory
universe u

theorem comparison_bijective {P A B : Type*} {valid : P → Prop} {orbit : P → P → Prop}
    {source : P → A → Prop} {target : P → B → Prop}
    (candidate : OrbitChecks valid (fun _ => True) orbit source)
    (model : OrbitChecks valid (fun _ => True) orbit target)
    (f : A → B) (compat : ∀ p x, source p x → target p (f x)) :
    Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨p,hp⟩ := candidate.covered x trivial
    obtain ⟨q,hq⟩ := candidate.covered y trivial
    exact (candidate.separates _ _ _ _ hp hq).mpr
      ((model.separates _ _ _ _ (compat _ _ hp) (compat _ _ hq)).mp h)
  · intro y
    obtain ⟨p,hp⟩ := model.covered y trivial
    obtain ⟨x,hx⟩ := candidate.full p (model.source p y hp)
    exact ⟨x,model.single _ _ _ (compat _ _ hx) hp⟩

theorem bijective_on_fibers {A B C : Type*} (p : A → C) (q : B → C)
    (f : A → B) (compat : ∀ x, q (f x) = p x)
    (bij : ∀ c : C, Function.Bijective (fun a : {x // p x = c} =>
      (⟨f a.val,(compat a.val).trans a.property⟩ : {y // q y = c}))) :
    Function.Bijective f := by
  constructor
  · intro x y h
    have e : p y = p x := (compat y).symm.trans ((congrArg q h.symm).trans (compat x))
    have eq : (⟨x,rfl⟩ : {a // p a = p x}) = ⟨y,e⟩ :=
      (bij (p x)).1 (Subtype.ext h)
    exact congrArg Subtype.val eq
  · intro y
    obtain ⟨x,hx⟩ := (bij (q y)).2 ⟨y,rfl⟩
    exact ⟨x.val,congrArg Subtype.val hx⟩

variable {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem classified_atlas (f : X ⟶ Y) (q : Y ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    [CharZero (Y.residueField (f (genericPoint X)))]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (charts : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∃ (P : Type u) (valid : P → Prop) (orbit : P → P → Prop)
        (src : P → {x : Spec (.of K) ⟶ X // (x ≫ f) ≫ q = s} → Prop)
        (tgt : P → {y : Spec (.of K) ⟶ Y // y ≫ q = s} → Prop),
        OrbitChecks valid (fun _ => True) orbit src ∧
        OrbitChecks valid (fun _ => True) orbit tgt ∧
        ∀ p x, src p x → tgt p ⟨x.val ≫ f,x.property⟩) :
    IsIso f := by
  apply classifying_isomorphism f normal
  intro K _ _
  apply bijective_on_fibers (fun x => (x ≫ f) ≫ q) (fun y => y ≫ q) _ (fun _ => rfl)
  intro s
  obtain ⟨P,v,o,src,tgt,h₁,h₂,h⟩ := charts K s
  exact comparison_bijective h₁ h₂ _ h

end Q473Plus.Effect.Atlas

