import Q473Plus.Cad.IncidenceLift

namespace Q473Plus.Cad

variable {G : Type*} [Group G] (D T : Subgroup G)

theorem geometric_transitive
    (surj : ∀ g : G, ∃ y ∈ T, y⁻¹ * g ∈ D)
    (a : G ⧸ T) : ∃ d : D, QuotientGroup.mk (d : G) = a := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y,hy,hd⟩ := surj g⁻¹
  refine ⟨⟨(y⁻¹ * g⁻¹)⁻¹,D.inv_mem hd⟩, ?_⟩
  symm
  apply QuotientGroup.eq.mpr
  change g⁻¹ * (y⁻¹ * g⁻¹)⁻¹ ∈ T
  simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_left] using hy

theorem geometric_cosets
    (surj : ∀ g : G, ∃ y ∈ T, y⁻¹ * g ∈ D) :
    ∃ e : (D ⧸ T.comap D.subtype) ≃ (G ⧸ T),
      ∀ d : D, e (QuotientGroup.mk d) = QuotientGroup.mk (d : G) := by
  let f : (D ⧸ T.comap D.subtype) → (G ⧸ T) :=
    Quotient.lift (fun d : D => QuotientGroup.mk (d : G)) (by
      intro a b h
      apply QuotientGroup.eq.mpr
      have hh := QuotientGroup.eq.mp (show (QuotientGroup.mk a : D ⧸ T.comap D.subtype) =
        QuotientGroup.mk b from Quotient.sound h)
      exact hh)
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    change (QuotientGroup.mk (x : G) : G ⧸ T) = QuotientGroup.mk (y : G) at h
    have hh := QuotientGroup.eq.mp h
    apply QuotientGroup.eq.mpr
    exact hh
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨d,hd⟩ := geometric_transitive D T surj a
    exact ⟨QuotientGroup.mk d,hd⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

theorem geometric_degree (surj : ∀ g : G, ∃ y ∈ T, y⁻¹ * g ∈ D)
    {Y : Type*} (e : Y ≃ G ⧸ T) :
    Nat.card Y = (T.comap D.subtype).index := by
  obtain ⟨u,_⟩ := geometric_cosets D T surj
  exact Nat.card_congr (e.trans u.symm)

end Q473Plus.Cad
