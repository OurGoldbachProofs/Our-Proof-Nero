import Q484.JointCrystal.CurveBoxJetDual

namespace Q484.JointCrystal

theorem curveBoxJetPull {K G A : Type*} [Field K] [AddCommGroup G] [AddCommGroup A]
    (π : G →+ A) (j : Additive (DualNumber K)ˣ →+ G) (f : G →+ Additive Kˣ)
    (sur : Function.Surjective π) (inj : Function.Injective j)
    (ker : ∀ x, π x = 0 ↔ ∃ u, j u = x)
    (compat : ∀ u, f (j u) = curveBoxJetRed K u) :
    ∃ κ : K →+ f.ker, (∀ t, (κ t).val = j (curveBoxJetIncl K t)) ∧
      Function.Injective κ ∧ Function.Surjective (π.comp f.ker.subtype) ∧
      (∀ x, (π.comp f.ker.subtype) x = 0 ↔ ∃ t, κ t = x) := by
  let κ : K →+ f.ker := (j.comp (curveBoxJetIncl K)).codRestrict f.ker (by
    intro t
    change f (j (curveBoxJetIncl K t)) = 0
    rw [compat]
    exact (curveBoxJetRed_exact K _).mpr ⟨t, rfl⟩)
  refine ⟨κ, fun _ => rfl, ?_, ?_, ?_⟩
  · intro s t h
    apply curveBoxJetIncl_injective K
    apply inj
    exact congrArg (fun x : f.ker => x.val) h
  · intro a
    obtain ⟨x, hx⟩ := sur a
    obtain ⟨u, hu⟩ := curveBoxJetRed_surjective K (f x)
    have hz : f (x - j u) = 0 := by rw [map_sub, compat, hu, sub_self]
    refine ⟨⟨x - j u, hz⟩, ?_⟩
    change π (x - j u) = a
    rw [map_sub, (ker (j u)).mpr ⟨u, rfl⟩, sub_zero, hx]
  · intro x
    change π x.val = 0 ↔ ∃ t, κ t = x
    constructor
    · intro h
      obtain ⟨u, hu⟩ := (ker _).mp h
      have hz : curveBoxJetRed K u = 0 := by
        rw [← compat, hu]
        exact x.property
      obtain ⟨t, ht⟩ := (curveBoxJetRed_exact K u).mp hz
      refine ⟨t, Subtype.ext ?_⟩
      change j (curveBoxJetIncl K t) = x.val
      rw [ht, hu]
    · rintro ⟨t, rfl⟩
      exact (ker _).mpr ⟨curveBoxJetIncl K t, rfl⟩

end Q484.JointCrystal
