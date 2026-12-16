import Q484.Upper.Actual

namespace Q484.Stopping

open Q484.Upper

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  (e : G ≃+ H) (S T : AddSubgroup G)

private def targetRestriction : S ≃+ S.map e.toAddMonoidHom where
  toFun x := ⟨e x, x, x.property, rfl⟩
  invFun y := ⟨e.symm y, by
    obtain ⟨a, ha, he⟩ := y.property
    rw [← he]
    exact (show e.symm (e a) = a from e.symm_apply_apply a).symm ▸ ha⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem target_index :
    (S.map e.toAddMonoidHom).index = S.index := S.index_map_equiv e

theorem target_sup_index :
    (S.map e.toAddMonoidHom ⊔ T.map e.toAddMonoidHom).index = (S ⊔ T).index := by
  rw [← AddSubgroup.map_sup]
  exact target_index e _

private theorem target_inf :
    S.map e.toAddMonoidHom ⊓ T.map e.toAddMonoidHom =
      (S ⊓ T).map e.toAddMonoidHom := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩
    have h : b = a := e.injective he
    exact ⟨a, ⟨ha, h ▸ hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

theorem target_relIndex :
    (S.map e.toAddMonoidHom).relIndex (T.map e.toAddMonoidHom) = S.relIndex T := by
  have h : (S.map e.toAddMonoidHom).comap (T.map e.toAddMonoidHom).subtype =
      (S.comap T.subtype).map (targetRestriction e T).toAddMonoidHom := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, he⟩ := (show x.val ∈ S.map e.toAddMonoidHom from hx)
      obtain ⟨b, hb, hb'⟩ := x.property
      have hab : a = b := e.injective (he.trans hb'.symm)
      exact ⟨⟨b, hb⟩, show b ∈ S from hab ▸ ha, Subtype.ext hb'⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.val, ha, rfl⟩
  change ((S.map e.toAddMonoidHom).comap (T.map e.toAddMonoidHom).subtype).index = _
  rw [h]
  exact target_index (targetRestriction e T) _

theorem target_quotient_card :
    Nat.card ((S.map e.toAddMonoidHom) ⧸
      ((S.map e.toAddMonoidHom ⊓ T.map e.toAddMonoidHom).comap
        (S.map e.toAddMonoidHom).subtype)) =
      Nat.card (S ⧸ ((S ⊓ T).comap S.subtype)) := by
  rw [target_inf]
  exact target_relIndex e (S ⊓ T) S

theorem target_frequency_budget {b : ℕ} (hb : FrequencyBudget S T b) :
    FrequencyBudget (S.map e.toAddMonoidHom) (T.map e.toAddMonoidHom) b := by
  unfold FrequencyBudget
  rw [target_sup_index, target_index, target_inf, target_relIndex,
    Nat.card_congr (targetRestriction e T).toEquiv.symm,
    Nat.card_congr (targetRestriction e (S ⊓ T)).toEquiv.symm]
  exact hb

end Q484.Stopping
