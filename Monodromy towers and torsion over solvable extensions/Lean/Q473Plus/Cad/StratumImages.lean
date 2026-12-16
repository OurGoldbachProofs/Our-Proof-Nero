import Q473Plus.Cad.Transport

open Set

namespace Q473Plus.Cad

variable {X G Γ ι : Type*} [Group G] [Group Γ] [MulAction G ι]

theorem stratum_images (C : Set (Set X))
    (wf : WellFounded (fun A B : ↥C => A.val ⊂ B.val)) (L : X → Subgroup G)
    (step : ∀ Y ∈ C, Y.Nonempty →
      ∃ Z ∈ C, Z ⊂ Y ∧ ∃ R : Set (Subgroup G), R.Finite ∧
        ∀ x ∈ Y \ Z, ∃ H ∈ R, ∃ a : G, L x = H.map (MulAut.conj a).toMonoidHom)
    (Y : Set X) (hy : Y ∈ C) :
    ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x ∈ Y, ∃ H ∈ R, ∃ a : G,
      L x = H.map (MulAut.conj a).toMonoidHom := by
  suffices h : ∀ T : ↥C, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x ∈ T.val, ∃ H ∈ R,
      ∃ a : G, L x = H.map (MulAut.conj a).toMonoidHom from h ⟨Y,hy⟩
  intro T
  induction T using wf.induction with
  | h T ih =>
    by_cases ht : T.val.Nonempty
    · obtain ⟨Z,hz,hlt,R,hr,hs⟩ := step T.val T.property ht
      obtain ⟨K,hk,hk'⟩ := ih ⟨Z,hz⟩ hlt
      refine ⟨R ∪ K, hr.union hk, fun x hx => ?_⟩
      by_cases h : x ∈ Z
      · obtain ⟨A,ha,he⟩ := hk' x h
        exact ⟨A, Or.inr ha, he⟩
      · obtain ⟨A,ha,he⟩ := hs x ⟨hx,h⟩
        exact ⟨A, Or.inl ha, he⟩
    · exact ⟨∅, finite_empty, fun x hx => (ht ⟨x,hx⟩).elim⟩

theorem configuration_images [Finite ι] (A : StalkAction G Γ ι)
    (C : Set (Set X)) (htop : univ ∈ C)
    (wf : WellFounded (fun Y Z : ↥C => Y.val ⊂ Z.val))
    (L : X → Subgroup G) (i : X → ι)
    (step : ∀ Y ∈ C, Y.Nonempty →
      ∃ Z ∈ C, Z ⊂ Y ∧ ∃ R : Set (Subgroup G), R.Finite ∧
        ∀ x ∈ Y \ Z, ∃ H ∈ R, ∃ a : G, L x = H.map (MulAut.conj a).toMonoidHom) :
    ∃ R : Set (Subgroup Γ), R.Finite ∧ ∀ x, ∃ H ∈ R, ∃ a : Γ,
      blockImage (MulAction.stabilizer G (i x)) (A.onBlock (i x)) (L x) =
        H.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨R,hr,hs⟩ := stratum_images C wf L step univ htop
  exact A.finite_projected R hr L i (fun x => hs x (mem_univ x))

end Q473Plus.Cad
