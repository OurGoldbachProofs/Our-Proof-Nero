import Q484.Spectral.IncidentMult

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {s t : ℕ}

private theorem diagonal_ite (p q : Prop) (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    @ite ℂ p dp 1 0 = @ite ℂ q dq 1 0 := by
  cases dp <;> cases dq <;> first | rfl | tauto

def incidentDiagonal (d : ℕ) (e : SharedEdge s t) (x : ∀ i, incidentBasis d e i) : ℂ :=
  if ∃ a : edgeAlphabet d e, ∀ i (h : i ∈ edgeSupport e), x i h = a then 1 else 0

theorem bitTensor_incidentDiagonal (d t : ℕ) (k : Fin t) (i : Fin s) :
    bitTensor d t k i sharedBit = incidentDiagonal d (k, some i) := by
  funext x
  unfold bitTensor sharedBit incidentDiagonal
  refine @diagonal_ite _ _ _ _ ?_
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨x (.inr i) rfl, ?_⟩
    rintro (j | j) h
    · fin_cases j
      · exact hl
      · exact hr
    · change some i = some j at h
      have hij := Option.some.inj h
      subst j
      rfl
  · rintro ⟨a, h⟩
    exact ⟨(h (.inl 0) trivial).trans (h (.inr i) rfl).symm,
      (h (.inl 1) trivial).trans (h (.inr i) rfl).symm⟩

theorem dataTensor_incidentDiagonal (d t : ℕ) (k : Fin t) :
    dataTensor (s := s) d t k (sharedData d) = incidentDiagonal d (k, none) := by
  funext x
  unfold dataTensor sharedData incidentDiagonal
  refine @diagonal_ite _ _ _ _ ?_
  constructor
  · intro he
    refine ⟨x (.inl 0) trivial, ?_⟩
    rintro (j | j) h
    · fin_cases j
      · rfl
      · exact he
    · change none = some j at h
      cases h
  · rintro ⟨a, h⟩
    exact (h (.inl 1) trivial).trans (h (.inl 0) trivial).symm

end
end Q484.Spectral
