import Q473Plus.Surface.Readout

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

theorem readout_eq (D t c a b v w u z d e : R)
    (hn : a^2-D*b^2=1) (hu : IsUnit (u^2-D*z^2))
    (eu : u = a*v+D*b*w) (ez : z = b*v+a*w)
    (hi : d ∣ t^2) (hj : e ∣ t^2)
    (hx : d ∣ t*(-u*w-z*v)) (hy : e ∣ t*(-u*w-z*v))
    (hs : d ∣ t*c*(u*v+D*z*w))
    (hd : t*(-u*w-z*v) ∣ d ∨ t*c*(u*v+D*z*w) ∣ d)
    (he : t*(-u*w-z*v) ∣ e ∨ t^2 ∣ e) :
    (surfaceProduct D t c a b v w).map (readout u z) =
      Submodule.prod (Ideal.span {d}) (Ideal.span {e}) := by
  apply le_antisymm
  · apply readout_upper D t c a b v w u z eu ez
    all_goals rwa [Ideal.mem_span_singleton]
  rintro ⟨x,y⟩ ⟨h₁,h₂⟩
  have hdx : d ∣ x := Ideal.mem_span_singleton.mp h₁
  have hey : e ∣ y := Ideal.mem_span_singleton.mp h₂
  let T := (surfaceProduct D t c a b v w).map (readout u z)
  have left : (x,0) ∈ T := by
    rcases hd with h | h
    · obtain ⟨k,rfl⟩ := h.trans hdx
      simpa [T] using readout_semi D t c a b v w u z k 0 0
    · obtain ⟨k,rfl⟩ := h.trans hdx
      simpa [T] using readout_semi D t c a b v w u z 0 0 k
  have right : (0,y) ∈ T := by
    rcases he with h | h
    · obtain ⟨k,rfl⟩ := h.trans hey
      simpa [T] using readout_semi D t c a b v w u z 0 k 0
    · obtain ⟨k,rfl⟩ := h.trans hey
      obtain ⟨X,hX⟩ := readout_surj D u z hu (0,k)
      exact ⟨_,surface_floor D t c a b v w hn X,by rw [map_smul,hX]; simp⟩
  simpa [T] using T.add_mem left right

theorem pair_index {V : Type*} [AddCommGroup V] [Module R V]
    (P : Submodule R V) (f : V →ₗ[R] R × R) (I J : Ideal R)
    (hs : Function.Surjective f) (hk : LinearMap.ker f ≤ P)
    (hm : P.map f = Submodule.prod I J) :
    Nat.card (V ⧸ P) = Nat.card (R ⧸ I) * Nat.card (R ⧸ J) := by
  let g := (I.mkQ.prodMap J.mkQ).comp f
  have sur : Function.Surjective g := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := I.mkQ_surjective x
    obtain ⟨b,rfl⟩ := J.mkQ_surjective y
    obtain ⟨v,hv⟩ := hs (a,b)
    exact ⟨v, by simp [g,hv]⟩
  have ker : LinearMap.ker g = P := by
    rw [← sup_eq_left.mpr hk, ← Submodule.comap_map_eq, hm]
    ext x
    change (I.mkQ (f x).1,J.mkQ (f x).2) = (0,0) ↔ (f x).1 ∈ I ∧ (f x).2 ∈ J
    rw [Prod.mk.injEq]
    exact and_congr (Submodule.Quotient.mk_eq_zero I) (Submodule.Quotient.mk_eq_zero J)
  rw [← ker,← Nat.card_prod]
  exact Nat.card_congr (LinearMap.quotKerEquivOfSurjective g sur).toEquiv

end Q473Plus.Surface
