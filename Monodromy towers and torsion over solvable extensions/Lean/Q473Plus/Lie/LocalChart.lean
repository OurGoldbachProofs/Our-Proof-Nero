import Q473Plus.Lie.Clear
namespace Q473Plus.Lie.Greenberg
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B]

theorem clear_chart (M : Submonoid A) [IsLocalization M B] (b : B) :
    ∃ a : A, ∃ u : Bˣ, algebraMap A B a = (u : B)*b := by
  obtain ⟨⟨x,s⟩,h⟩ := IsLocalization.surj M b
  obtain ⟨u,hu⟩ := IsLocalization.map_units B s
  refine ⟨x,u,?_⟩
  rw [hu,mul_comm]
  exact h.symm

theorem chart_zero (hm : ∀ a ∈ M, ∃ n : ℕ, 0 < n ∧ a = n)
    {R X : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (ev : A →+* (X → R)) (F : Set A) (g : A)
    (hg : algebraMap A B g ∈ rational (algebraMap A B) F)
    (x : X) (hx : ∀ h ∈ ev '' F, h x = 0) : ev g x = 0 := by
  rw [rational,← Ideal.map_span,IsLocalization.algebraMap_mem_map_algebraMap_iff M B] at hg
  obtain ⟨d,hd,hg⟩ := hg
  obtain ⟨n,hn,rfl⟩ := hm d hd
  let e := (Pi.evalRingHom (fun _ : X => R) x).comp ev
  have le : Ideal.span F ≤ RingHom.ker e :=
    Ideal.span_le.mpr fun a ha => hx _ ⟨a,ha,rfl⟩
  have h := RingHom.mem_ker.mp (le hg)
  rw [map_mul,map_natCast] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Q473Plus.Lie.Greenberg

