import Q484.Spectral.StationEmbedding
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral

variable {s t : ℕ}

theorem edgeSupport_nonempty (e : SharedEdge s t) : (edgeSupport e).Nonempty :=
  ⟨.inl 0, trivial⟩

theorem edgeSupport_image_none (s : ℕ) (U : ℝ) (k : Fin t) :
    chainPosition s U '' edgeSupport (k, none) = {(0, 0), (1, 0)} := by
  ext p
  constructor
  · rintro ⟨i | i, hi, rfl⟩
    · fin_cases i <;> simp [chainPosition]
    · change (none : Option (Fin s)) = some i at hi
      cases hi
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨.inl 0, trivial, by simp [chainPosition]⟩
    · exact ⟨.inl 1, trivial, by simp [chainPosition]⟩

theorem edgeSupport_image_some (U : ℝ) (k : Fin t) (i : Fin s) :
    chainPosition s U '' edgeSupport (k, some i) =
      {(0, 0), (1, 0), stationPoint (U ^ 20)⁻¹ (stationAbscissa s U (i.val + 1))} := by
  ext p
  constructor
  · rintro ⟨j | j, hj, rfl⟩
    · fin_cases j <;> simp [chainPosition]
    · change some i = some j at hj
      obtain rfl := Option.some.inj hj
      exact Or.inr (Or.inr rfl)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨.inl 0, trivial, by simp [chainPosition]⟩
    · exact ⟨.inl 1, trivial, by simp [chainPosition]⟩
    · exact ⟨.inr i, rfl, rfl⟩

theorem edgeAlphabet_card_none (s d : ℕ) (k : Fin t) :
    Fintype.card (edgeAlphabet d ((k, none) : SharedEdge s t)) = d :=
  Fintype.card_fin d

theorem edgeAlphabet_card_some (d : ℕ) (k : Fin t) (i : Fin s) :
    Fintype.card (edgeAlphabet d (k, some i)) = 2 :=
  Fintype.card_fin 2

end Q484.Spectral
