import Q473Plus.Effect.ClassifiedAtlas

namespace Q473Plus.Effect.Atlas
open Module
variable {P A B k : Type*} [Field k] {n : ℕ}
  {V : B → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module k (V y)]
  [∀ y, FiniteDimensional k (V y)]

theorem canonical_frames (dim : ∀ y, finrank k (V y) = n)
    (embed : ∀ y, (V y ≃ₗ[k] (Fin n → k)) → P)
    (move : ((Fin n → k) ≃ₗ[k] (Fin n → k)) → P → P)
    (equiv : ∀ y f g, move g (embed y f) = embed y (f.trans g))
    (forget : ∀ y z f g, embed y f = embed z g → y = z) :
    OrbitChecks (fun p => ∃ y f, embed y f = p) (fun _ : B => True)
      (fun p q => ∃ g, move g p = q) (framed embed id) := by
  have frames (y : B) : Nonempty (V y ≃ₗ[k] (Fin n → k)) :=
    ⟨(finBasisOfFinrankEq k _ (dim y)).equivFun⟩
  have h := frame_checks embed (id : B → B) Function.injective_id frames
    (fun p q => ∃ g, move g p = q)
    (fun y f g => ⟨g,equiv y f g⟩)
    (fun y f p h => by
      obtain ⟨g,hg⟩ := h
      exact ⟨g,(equiv y f g).symm.trans hg⟩) forget
  have e : (fun x : B => x ∈ Set.range (id : B → B)) = (fun _ => True) := by
    funext x
    exact propext (iff_true_intro ⟨x,rfl⟩)
  rw [e] at h
  exact h

theorem unique_presentation {valid : P → Prop} {orbit : P → P → Prop}
    {tgt : P → B → Prop} (model : OrbitChecks valid (fun _ => True) orbit tgt)
    (family : A → P) (good : ∀ a, valid (family a))
    (unique : ∀ p, valid p → ∃! a, orbit (family a) p)
    (f : A → B) (classifies : ∀ a, tgt (family a) (f a)) :
    Function.Bijective f := by
  constructor
  · intro x y e
    have h := (model.separates _ _ _ _ (classifies x) (classifies y)).mp e
    exact (unique _ (good y)).unique h (model.fiber _ _ _ (classifies y) (classifies y))
  · intro y
    obtain ⟨p,hp⟩ := model.covered y trivial
    obtain ⟨a,ha,_⟩ := unique p (model.source _ _ hp)
    exact ⟨a,(model.separates _ _ _ _ (classifies a) hp).mpr ha⟩

end Q473Plus.Effect.Atlas
