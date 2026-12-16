import Q484.Spectral.IdentityEdges

namespace Q484.Spectral
noncomputable section
open scoped Classical

abbrev SharedEdge (s t : ℕ) := Fin t × Option (Fin s)

variable {s d t : ℕ}

/- In copy k the data edge (k,none) meets only the endpoints.
   Edge (k,some j) also meets bit station j. -/
def edgeSupport (e : SharedEdge s t) : Set (ChainSites s) := {i | match i with
  | .inl _ => True
  | .inr j => e.2 = some j}

def edgeAlphabet (d : ℕ) (e : SharedEdge s t) : Type :=
  match e.2 with
  | none => Fin d
  | some _ => Fin 2

abbrev IncidentWord (s d t : ℕ) (i : ChainSites s) :=
  ∀ e : SharedEdge s t, i ∈ edgeSupport e → edgeAlphabet d e

def incidentEquiv (s d t : ℕ) (i : ChainSites s) :
    siteBasis s d t i ≃ IncidentWord s d t i := by
  cases i with
  | inl j =>
    refine ⟨?_, fun y k => ((fun l => y (k,some l) trivial), y (k,none) trivial), ?_, ?_⟩
    · rintro x ⟨k,_ | l⟩ _
      · exact (x k).2
      · exact (x k).1 l
    · intro x
      rfl
    · intro y
      funext e h
      rcases e with ⟨k,_ | l⟩ <;> rfl
  | inr j =>
    refine ⟨?_, fun y k => y (k,some j) rfl, ?_, ?_⟩
    · rintro x ⟨k,l⟩ h
      change l = some j at h
      subst l
      exact x k
    · intro x
      rfl
    · intro y
      funext e h
      rcases e with ⟨k,l⟩
      change l = some j at h
      subst l
      rfl

def edgeAgreement (x : ∀ i, IncidentWord s d t i) (e : SharedEdge s t) : Prop :=
  ∀ i (h : i ∈ edgeSupport e), x i e h = x (.inl 0) e trivial

theorem allEdgesAgree (x : ∀ i, siteBasis s d t i) :
    (∀ e, edgeAgreement (fun i => incidentEquiv s d t i (x i)) e) ↔
      grouped s d t (identityPower s d t) x = 1 := by
  rw [grouped_identity]
  constructor
  · intro h k
    have hl : (x (.inl 0) k).1 = fun i => x (.inr i) k :=
      funext fun i => (h (k,some i) (.inr i) rfl).symm
    exact ⟨hl, (funext fun i => h (k,some i) (.inl 1) trivial).trans hl,
      h (k,none) (.inl 1) trivial⟩
  · rintro h ⟨k,l⟩ i hi
    obtain ⟨hl,hr,hd⟩ := h k
    cases i with
    | inl j =>
      fin_cases j
      · rfl
      · cases l with
        | none => exact hd
        | some j => exact congrFun (hr.trans hl.symm) j
    | inr j =>
      change l = some j at hi
      subst l
      exact (congrFun hl j).symm

def sharedLabelProduct (x : ∀ i, IncidentWord s d t i) : ℂ :=
  ∏ e : SharedEdge s t, if edgeAgreement x e then 1 else 0

theorem grouped_sharedLabelProduct (x : ∀ i, siteBasis s d t i) :
    grouped s d t (identityPower s d t) x =
      sharedLabelProduct (fun i => incidentEquiv s d t i (x i)) := by
  unfold sharedLabelProduct
  by_cases h : grouped s d t (identityPower s d t) x = 1
  · rw [h]
    exact (Finset.prod_eq_one fun e _ => ite_eq_left ((allEdgesAgree x).mpr h e)).symm
  · have hz : grouped s d t (identityPower s d t) x = 0 := by
      unfold grouped identityPower at h ⊢
      split <;> simp_all
    rw [hz]
    obtain ⟨e,he⟩ := not_forall.mp (mt (allEdgesAgree x).mp h)
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)).symm

theorem identityPower_sharedLabelProduct (x : ChainEntries s d t) :
    (identityPower s d t x : ℂ) =
      sharedLabelProduct (fun i => incidentEquiv s d t i (groupLegs s d t x i)) := by
  simpa only [grouped, Equiv.symm_apply_apply] using grouped_sharedLabelProduct (groupLegs s d t x)

end
end Q484.Spectral
