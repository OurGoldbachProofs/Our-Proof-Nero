import Q484.Stopping.TargetReindex

namespace Q484.CompareFull
open Q484.Stopping

theorem principalRowMap {κ : Type} {N : ℕ} (S : AddSubgroup (κ → ZMod N)) :
    S.map (targetEquiv N (Equiv.refl κ)).toAddMonoidHom = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem principalRowIndex {κ : Type} {N m : ℕ} {S : AddSubgroup (κ → ZMod N)}
    (hindex : S.index = m) :
    (S.map (targetEquiv N (Equiv.refl κ)).toAddMonoidHom).index = m := by
  rw [principalRowMap, hindex]

end Q484.CompareFull
