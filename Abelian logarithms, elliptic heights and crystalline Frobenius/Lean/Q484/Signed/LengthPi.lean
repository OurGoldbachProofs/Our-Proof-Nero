import Q484.Signed.LengthProduct

namespace Q484.Signed
open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R]

theorem IsLocalCharacteristic.one (A : Type*) [AddCommGroup A] [Module R A]
    [Subsingleton A] : IsLocalCharacteristic A (1 : R) := by
  refine ⟨one_ne_zero, ?_⟩
  intro q hq P hp he
  have hz (y : LocalizedModule P.primeCompl A) : y = 0 := by
    induction y using LocalizedModule.induction_on with
    | _ x s => rw [Subsingleton.elim x 0, LocalizedModule.zero_mk]
  have hs : Subsingleton (LocalizedModule P.primeCompl A) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  rw [Module.length_eq_zero_iff.mpr hs]
  simp

universe u v

theorem isLocalCharacteristic_pi {ι : Type u} [Fintype ι] {A : ι → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] {a : ι → R}
    (ha : ∀ i, IsLocalCharacteristic (A i) (a i)) :
    IsLocalCharacteristic (∀ i, A i) (∏ i, a i) := by
  revert a
  revert A
  refine Fintype.induction_empty_option (P := fun (ι : Type u) [inst : Fintype ι] =>
    ∀ {A : ι → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] {a : ι → R},
      (∀ i, IsLocalCharacteristic (A i) (a i)) →
        IsLocalCharacteristic (∀ i, A i) (∏ i, a i)) ?_ ?_ ?_ ι
  · intro α β _ e ih A _ _ a ha
    letI := Fintype.ofEquiv β e.symm
    rw [← Equiv.prod_comp e a]
    exact IsLocalCharacteristic.of_equiv (LinearEquiv.piCongrLeft R A e).symm
      (ih (A := fun i => A (e i)) (a := fun i => a (e i)) (fun i => ha (e i)))
  · intro A _ _ a ha
    rw [Fintype.prod_empty]
    exact IsLocalCharacteristic.one _
  · intro α _ ih A _ _ a ha
    rw [Fintype.prod_option]
    exact IsLocalCharacteristic.of_equiv (LinearEquiv.piOptionEquivProd R (M := A))
      ((ha none).prod (ih (A := fun i => A (some i)) (a := fun i => a (some i))
        (fun i => ha (some i))))

end Q484.Signed
