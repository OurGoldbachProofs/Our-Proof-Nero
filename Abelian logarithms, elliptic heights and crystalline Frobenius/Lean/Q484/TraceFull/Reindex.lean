import Q484.Quant.StationCoordinate

namespace Q484.TraceFull
open Q484.Quant Q484.Smooth Q484.Tensor

theorem slice_data_card (s d : ℕ) :
    Fintype.card (sliceData d 1 (2^s) s) = d := by
  simp [sliceData, Fintype.card_fun, Nat.div_self (show 0 < 2^s by positivity)]

theorem slice_transport (s d : ℕ) (P : ℕ → ℕ → Prop)
    (h : P (1*s) (Fintype.card (sliceData d 1 (2^s) s))) : P s d := by
  rwa [one_mul, slice_data_card] at h

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A change of station labels permutes the entire array of linear
functionals, with no assumptions about its entries. -/
noncomputable def stationReadEquiv (H m N s : ℕ) :
    ((sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ) ≃
    ((Fin 3 → Fin (m*s) → Fin 2) →
      (Fin 2 → Fin (Fintype.card (sliceData H m N s))) → E →L[ℂ] ℂ) where
  toFun := stationRead
  invFun read a b :=
    let x := (sliceCoords H m N s).symm (a.1, a.2, b)
    read x.1 x.2
  left_inv coord := by
    funext a b
    simp only [stationRead, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv read := by
    funext u v
    simp only [stationRead, Prod.mk.eta, Equiv.symm_apply_apply]

variable {E}

/-- The motive may quantify all the rest of the data depending on the
two dimensions and the readout, including grouped sites and tensor powers. -/
theorem station_transport (s d : ℕ)
    (P : ∀ a b : ℕ, ((Fin 3 → Fin a → Fin 2) → (Fin 2 → Fin b) → E →L[ℂ] ℂ) → Prop)
    (h : ∀ coord : (sliceWords 1 s × sliceEndpoint d 1 (2^s) s) →
        sliceEndpoint d 1 (2^s) s → E →L[ℂ] ℂ,
      P (1*s) (Fintype.card (sliceData d 1 (2^s) s)) (stationRead coord)) :
    ∀ read, P s d read := by
  refine slice_transport s d (fun a b => ∀ read, P a b read) ?_
  intro read
  obtain ⟨coord, rfl⟩ := (stationReadEquiv E d 1 (2^s) s).surjective read
  exact h coord

end Q484.TraceFull
