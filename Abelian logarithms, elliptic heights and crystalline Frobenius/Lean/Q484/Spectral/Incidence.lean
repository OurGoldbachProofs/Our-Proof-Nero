import Q484.Spectral.DirectSum

namespace Q484.Spectral
open scoped Classical

variable {S I : Type} {E : S → Type}

abbrev incidenceBasis (p : I → S) (D : I → Type) (s : S) :=
  (i : {i // p i = s}) → D i.val

def incidenceEquiv (p : I → S) (D : I → Type) :
    (∀ i, D i) ≃ (∀ s, incidenceBasis p D s) where
  toFun y _ i := y i.val
  invFun z i := z (p i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv z := by
    funext s i
    rcases i with ⟨j, rfl⟩
    rfl

noncomputable def incidenceMap (p : I → S) (D : I → Type)
    (read : ∀ s, E s → incidenceBasis p D s) (s : S) :
    Matrix (E s) (incidenceBasis p D s) ℂ :=
  fun x y => if y = read s x then 1 else 0

noncomputable def incidenceTensor (p : I → S) (D : I → Type) (T : (∀ i, D i) → ℂ) :
    (∀ s, incidenceBasis p D s) → ℂ := fun z => T ((incidenceEquiv p D).symm z)

theorem incidenceRestriction [Fintype S] [Fintype I] (p : I → S) (D : I → Type)
    [∀ i, Fintype (D i)] (read : ∀ s, E s → incidenceBasis p D s) (T : (∀ i, D i) → ℂ) :
    contractSites (incidenceMap p D read) (incidenceTensor p D T) =
      fun x => T (fun i => read (p i) (x (p i)) ⟨i, rfl⟩) := by
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single (fun s => read s (x s))]
  · simp [incidenceMap, incidenceTensor, incidenceEquiv]
  · intro y _ hy
    obtain ⟨s, hs⟩ := not_forall.mp (mt funext hy)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [incidenceMap, hs]), zero_mul]
  · simp

def incidenceRead (p : I → S) (D : I → Type)
    (leg : ∀ i, E (p i) → D i) (s : S) (x : E s) : incidenceBasis p D s :=
  fun i => leg i.val (i.property.symm ▸ x)

theorem incidenceLegs [Fintype S] [Fintype I] (p : I → S) (D : I → Type)
    [∀ i, Fintype (D i)] (leg : ∀ i, E (p i) → D i) (T : (∀ i, D i) → ℂ) :
    contractSites (incidenceMap p D (incidenceRead p D leg)) (incidenceTensor p D T) =
      fun x => T (fun i => leg i (x (p i))) :=
  incidenceRestriction p D (incidenceRead p D leg) T

end Q484.Spectral
